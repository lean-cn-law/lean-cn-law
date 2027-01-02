"""Bounded ordinary CI build execution; resource failure is not proof failure."""
from __future__ import annotations
from dataclasses import dataclass
import os
from pathlib import Path
import signal
import subprocess as sp
import time
import json
import hashlib
import re
import sys
import threading

GIB=2**30
HARD_MEMORY=GIB
ADMISSION=2*GIB
SOFT_MEMORY=2*GIB

class ResourceStop(RuntimeError):
    """Only an observed memory guard permits a smaller ordinary retry."""
    def __init__(self,reason,telemetry):
        super().__init__(reason);self.reason=reason;self.telemetry=telemetry

def memory_snapshot(proc=Path('/proc'),cgroup=Path('/sys/fs/cgroup')):
    host=None;limits=[]
    try:
        host=int(next(x.split()[1] for x in (proc/'meminfo').read_text().splitlines()
                      if x.startswith('MemAvailable:')))*1024
    except (OSError,ValueError,StopIteration):pass
    try:
        member=next(x.split(':',2)[2] for x in (proc/'self/cgroup').read_text().splitlines()
                    if x.startswith('0::'))
        leaf=cgroup/member.lstrip('/')
        if cgroup not in (leaf,*leaf.parents):raise ValueError('invalid cgroup path')
        for folder in (leaf,*leaf.parents):
            if folder!=cgroup and cgroup not in folder.parents:break
            if not (folder/'memory.max').is_file():continue
            maximum=(folder/'memory.max').read_text().strip()
            if maximum=='max':continue
            current=int((folder/'memory.current').read_text())
            events={}
            try:events={k:int(v) for k,v in (line.split() for line in (folder/'memory.events').read_text().splitlines())}
            except (OSError,ValueError):pass
            limits.append({'path':str(folder.relative_to(cgroup)), 'max':int(maximum),
                           'current':current,'headroom':max(0,int(maximum)-current),'events':events})
    except (OSError,ValueError,StopIteration):pass
    candidates=[('host',host)] if host is not None else []
    candidates.extend(('cgroup:'+x['path'],x['headroom']) for x in limits)
    who,avail=min(candidates,key=lambda x:x[1]) if candidates else ('unknown',None)
    return {'host_available':host,'limits':limits,'limiting':who,'available':avail}

def compiler_source(argv,root):
    """Only report the actual input .lean path in the current repository; never argv/env."""
    if root is None:return None
    root=Path(root).resolve()
    found=[]
    for token in argv[1:]:
        try:
            p=Path(os.fsdecode(token))
            if p.suffix!='.lean' or not p.is_absolute():continue
            found.append(p.resolve().relative_to(root).as_posix())
        except (OSError,ValueError):continue
    return found[0] if len(found)==1 else None


class OrdinaryLeanDiagnostic:
    """Recognize only an actual Lake failed build block and its matching Lean source diagnostic."""
    building=re.compile(r'^✖ \[\d+/\d+\] Building .+$')
    trace=re.compile(r'^trace: .> .*?([^\s]+\.lean) -o ')
    error=re.compile(r'^error: (.+?\.lean):\d+:\d+:')
    def __init__(self,root):
        self.root=Path(root).resolve();self.failed=False;self.source=None;self.actual=None
    def feed(self,line):
        line=line.rstrip('\r\n')
        if self.building.fullmatch(line):self.failed=True;self.source=None
        elif re.match(r'^[⚠✔✖] \[\d+/\d+\]',line):self.failed=False;self.source=None
        elif self.failed and (m:=self.trace.match(line)):
            self.source=compiler_source([b'lean',os.fsencode(m.group(1))],self.root)
        elif self.failed and self.source is not None and (m:=self.error.match(line)):
            p=Path(m.group(1));p=p if p.is_absolute() else self.root/p
            try:actual=p.resolve().relative_to(self.root).as_posix()
            except (OSError,ValueError):return
            if actual==self.source and self.actual is None:self.actual=(actual,line)


def group_processes(pgid,proc=Path('/proc'),root=None):
    """Actual own-process-group RSS; shared pages may be counted twice."""
    rows=[]
    for path in proc.iterdir():
        if not path.name.isdigit():continue
        try:
            line=(path/'stat').read_text();tail=line[line.rfind(')')+2:].split()
            if int(tail[2])!=pgid:continue # stat fields: state,ppid,pgrp
            status=(path/'status').read_text().splitlines()
            rss=next((int(x.split()[1])*1024 for x in status if x.startswith('VmRSS:')),0)
            comm=(path/'comm').read_text().strip()
            argv=(path/'cmdline').read_bytes().split(b'\0')
            compiler=comm=='lean' and (b'--setup' in argv or b'-o' in argv)
            rows.append({'pid':int(path.name),'process':comm,'rss':rss,'compiler':compiler,'session':int(tail[3]),'start_ticks':int(tail[19])})
            if compiler:rows[-1]['source']=compiler_source(argv,root)
        except (OSError,ValueError,IndexError):continue
    return {'rss_sum':sum(r['rss'] for r in rows),'count':len(rows),
            'lean_count':sum(r['process']=='lean' for r in rows),
            'compiler_count':sum(r['compiler'] for r in rows),
            'top':sorted(rows,key=lambda x:-x['rss'])[:6]}


def single_ordinary_compiler(group,root,pgid,proc=Path('/proc')):
    """Seal the observed single compiler, its actual source and invocation.

    This is optional diagnostic evidence only: uncertain identity must retain
    ordinary bounded recovery. No argv or environment content is logged.
    """
    if group['compiler_count']!=1:return None
    rows=[row for row in group['top'] if row['compiler']]
    if len(rows)!=1:return None
    row=rows[0];source=row.get('source')
    if not source or row['session']!=pgid or row['rss']<=0:return None
    p=proc/str(row['pid'])
    try:
        def still_owned():
            stat=(p/'stat').read_text();tail=stat[stat.rfind(')')+2:].split()
            return int(tail[2])==pgid and int(tail[3])==pgid and int(tail[19])==row['start_ticks']
        if not still_owned():return None
        raw=(p/'cmdline').read_bytes()
        if compiler_source(raw.split(b'\0'),root)!=source:return None
        exe=(p/'exe').stat()
        digest=hashlib.sha256()
        digest.update(repr((exe.st_dev,exe.st_ino,exe.st_size,exe.st_mtime_ns)).encode())
        digest.update(b'\0');digest.update(raw)
        source_path=Path(root)/source
        source_sha=hashlib.sha256(source_path.read_bytes()).hexdigest()
        if not still_owned():return None
        return {'source':source,'source_sha256':source_sha,
                'compiler_invocation_sha256':digest.hexdigest()}
    except (OSError,ValueError,IndexError):return None


def group_identity(pgid,proc=Path('/proc')):
    """PID+starttime+session, to avoid signaling an unrelated reused PGID."""
    owned={}
    for path in proc.iterdir():
        if not path.name.isdigit():continue
        try:
            stat=(path/'stat').read_text();tail=stat[stat.rfind(')')+2:].split()
            if int(tail[2])==pgid and int(tail[3])==pgid:
                owned[int(path.name)]=int(tail[19])
        except (OSError,ValueError,IndexError):continue
    return owned

def stop_group(proc):
    # start_new_session gives this subprocess its own session/group. Verify
    # actual group membership and process birth times before a second signal.
    if proc.pid<=1 or proc.pid==os.getpgrp():raise RuntimeError('invalid private group')
    former=group_identity(proc.pid)
    if not former:
        if proc.poll() is None:raise RuntimeError('private build session missing')
        return
    try:os.killpg(proc.pid,signal.SIGTERM)
    except ProcessLookupError:pass
    try:proc.wait(timeout=10)
    except sp.TimeoutExpired:pass
    current=group_identity(proc.pid)
    if any(current.get(pid)==birth for pid,birth in former.items()):
        try:os.killpg(proc.pid,signal.SIGKILL)
        except ProcessLookupError:pass
    proc.wait(timeout=10)

def run_command(args,root,*,threads=1,allow_stale=False,soft=True,timeout=2400,label='build',
                max_group_rss=None,resource_floor=HARD_MEMORY,sample_interval=.5,completed=None):
    if threads not in (1,2,3):raise ValueError('unsafe build thread admission')
    if (type(resource_floor) is not int or resource_floor<HARD_MEMORY or
            max_group_rss is not None and (type(max_group_rss) is not int or max_group_rss<=0) or
            not .1<=sample_interval<=.5):
        raise ValueError('invalid stricter resource limits')
    start=time.monotonic();memory=memory_snapshot()
    available=memory['available']
    if available is None or available<max(ADMISSION,2*resource_floor):
        print('Partition admission stop',json.dumps(memory),flush=True)
        raise ResourceStop('memory-admission',memory)
    # Only ordinary build diagnostics can stop a mixed proof/resource failure.
    # Stock --no-build stale messages remain the official exit-3 control.
    observer=OrdinaryLeanDiagnostic(root) if 'build' in args and not allow_stale and '--no-build' not in args else None
    proc=sp.Popen(['timeout','--kill-after=30s',str(timeout)+'s',*args],cwd=root,
                  stdin=sp.DEVNULL,stdout=sp.PIPE if observer else None,stderr=sp.STDOUT,start_new_session=True,
                  env=dict(os.environ,LEAN_NUM_THREADS=str(threads)))
    reader=None;reader_errors=[]
    if observer:
        def forward():
            try:
                for raw in proc.stdout:
                    # Print every diagnostic verbatim before classifying it.
                    sys.stdout.buffer.write(raw);sys.stdout.buffer.flush()
                    observer.feed(raw.decode('utf8',errors='replace'))
            except Exception as exc:reader_errors.append(exc)
        reader=threading.Thread(target=forward,daemon=True);reader.start()
    peak=0;peak_lean=0;peak_compilers=0;minimum=available;low_samples=0;over_samples=0;last_log=start;reason=None
    try:
        while proc.poll() is None:
            now=time.monotonic();memory=memory_snapshot();group=group_processes(proc.pid,root=root)
            peak=max(peak,group['rss_sum']);peak_lean=max(peak_lean,group['lean_count']);peak_compilers=max(peak_compilers,group['compiler_count'])
            avail=memory['available']
            if avail is not None:minimum=min(minimum,avail)
            detail={'label':label,'threads':threads,'elapsed':round(now-start,3),
                    'memory':memory,'group':group,'peak_rss_sum':peak,'peak_lean_count':peak_lean,'peak_compiler_count':peak_compilers}
            if now-last_log>=30:
                print('Partition resource sample',json.dumps(detail),flush=True);last_log=now
            if reader_errors:raise RuntimeError('cannot preserve ordinary diagnostic stream') from reader_errors[0]
            if observer and observer.actual is not None:reason='ordinary-lean-error'
            elif avail is None:reason='memory-metric-unavailable'
            elif avail<resource_floor:reason='hard-memory'
            elif max_group_rss is not None and group['rss_sum']>max_group_rss:reason='hard-rss-cap'
            elif soft and threads>1:
                low_samples=low_samples+1 if avail<SOFT_MEMORY else 0
                if low_samples>=2:reason='soft-memory'
            # Lake uses the Lean task runtime; check actual compiler children rather
            # than inferring concurrency from the environment alone.
            if 'build' in args:
                over_samples=over_samples+1 if group['compiler_count']>threads else 0
                if reason is None and over_samples>=2:reason='compiler-concurrency-overrun'
            if reason is None and now-start>timeout+35:reason='command-timeout'
            if reason:
                if reason=='hard-memory' and threads==1 and peak_compilers==1 and observer:
                    identity=single_ordinary_compiler(group,root,proc.pid)
                    if identity is not None:detail['single_ordinary_compiler']=identity
                print('Partition resource stop',json.dumps({**detail,'reason':reason}),flush=True)
                stop_group(proc)
                if reader:reader.join(timeout=10)
                if observer and observer.actual is not None:
                    raise RuntimeError(f'{label}: actual ordinary Lean error, no resource retry: {observer.actual[1]}')
                if reader and (reader.is_alive() or reader_errors):raise RuntimeError('cannot finish ordinary diagnostic stream')
                if reason in ('hard-memory','soft-memory','compiler-concurrency-overrun'):
                    raise ResourceStop(reason,detail)
                raise RuntimeError(reason)
            time.sleep(sample_interval)
    finally:
        if proc.poll() is None:stop_group(proc)
        if reader:reader.join(timeout=10)
    if reader and (reader.is_alive() or reader_errors):raise RuntimeError('cannot finish ordinary diagnostic stream')
    if observer and observer.actual is not None:
        raise RuntimeError(f'{label}: actual ordinary Lean error, no resource retry: {observer.actual[1]}')
    elapsed=time.monotonic()-start;rc=proc.returncode
    print('Partition actual',label,args[:3],len(args),rc,round(elapsed,3),
          'threads',threads,'min_free_bytes',minimum,'peak_rss_sum',peak,'peak_lean_count',peak_lean,'peak_compiler_count',peak_compilers,flush=True)
    # Exit 3 is the official Lake --no-build stale/missing result. It never
    # excuses an actual ordinary build/proof failure.
    if rc==0:
        if completed is not None:
            completed.update(peak_rss_sum=peak,min_free_bytes=minimum,peak_compiler_count=peak_compilers)
        return rc
    if allow_stale and rc==3:return rc
    if rc==124:raise RuntimeError(f'{label}: actual command timed out (GNU timeout 124)')
    raise RuntimeError(f'{label}: actual command failed {rc}; no synthesized resource retry')

def wait_admission(timeout=60):
    deadline=time.monotonic()+timeout
    while True:
        m=memory_snapshot()
        if m['available'] is not None and m['available']>=ADMISSION:return
        if time.monotonic()>=deadline:raise RuntimeError('partition memory did not recover for ordinary retry')
        time.sleep(2)

def recover_batch(row,threads,run,*,resume=False,deadline=None,_prior_single=None):
    """Retry a memory-only interruption in smaller bounded ordinary batches.

    run(row,threads,stock) returns 0 or stock-stale 3; actual failures raise.
    Completed ordinary targets are reused only after stock rehash validation.
    Returns the reduced thread ceiling for all following batches.
    """
    if not row:return threads
    if deadline is not None and time.monotonic()>=deadline:
        raise RuntimeError('partition phase retry budget exhausted')
    if resume:
        wait_admission()
        try:state=run(row,1,True)
        except ResourceStop as error:
            if error.reason not in ('hard-memory','soft-memory','memory-admission','compiler-concurrency-overrun') or len(row)==1:raise
            midpoint=len(row)//2
            for chunk in (row[:midpoint],row[midpoint:]):
                threads=recover_batch(chunk,1,run,resume=True,deadline=deadline)
            return threads
        if state==0:return threads
        if state!=3:raise RuntimeError('invalid stock validation status')
    try:
        if run(row,threads,False)!=0:raise RuntimeError('actual ordinary build did not succeed')
        return threads
    except ResourceStop as error:
        if error.reason not in ('hard-memory','soft-memory','memory-admission','compiler-concurrency-overrun'):
            raise
        next_threads=max(1,threads-1)
        identity=(error.telemetry.get('single_ordinary_compiler')
                  if error.reason=='hard-memory' and threads==1 else None)
        if identity is not None and identity==_prior_single:
            raise RuntimeError('repeated single ordinary compiler exceeds memory budget: '+identity['source']) from error
        if len(row)==1 and threads==1:raise RuntimeError('single ordinary target exceeds memory budget') from error
        if len(row)>1:
            mid=len(row)//2
            chunks=(row[:mid],row[mid:])
        else:chunks=(row,)
        print('Partition recovery',error.reason,'targets',len(row),'chunks',[len(x) for x in chunks],
              'threads',threads,'→',next_threads,flush=True)
        for chunk in chunks:
            next_threads=recover_batch(chunk,next_threads,run,resume=True,deadline=deadline,_prior_single=identity)
        return next_threads

def verify_stock(row,run):
    """Every target's final ordinary stock check, split only on resource stop."""
    if not row:return
    try:
        if run(row)!=0:raise RuntimeError('final stock Lake validation failed')
    except ResourceStop as error:
        if error.reason not in ('hard-memory','soft-memory','memory-admission','compiler-concurrency-overrun') or len(row)==1:raise
        wait_admission()
        mid=len(row)//2
        verify_stock(row[:mid],run);verify_stock(row[mid:],run)
