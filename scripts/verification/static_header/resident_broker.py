"""Private same-job native compiler broker. Lake owns every real elabArts output/trace.
No external cache, snapshot, receipt, or alternate author parser is accepted.
Only the existing exact source/setup eligibility check can dispatch a resident call.
"""
from contextlib import contextmanager
from pathlib import Path
import json, os, re, select, socketserver, struct, subprocess, threading, time
import compiler

CAP=5*1024**3
FLOOR=4*1024**3
BOUND=32
MAX_MESSAGE=1024*1024

def require(ok,msg):
    if not ok: raise RuntimeError(msg)

def available_bytes():
    if Path('/proc/meminfo').is_file():
        # Same actual leaf/ancestor cgroup + host memory accounting as the
        # ordinary guarded Lake runner, not a separate resource estimate.
        from verification.ci_build_resources import memory_snapshot
        value=memory_snapshot()['available'];require(value is not None,'actual available memory unknown');return value
    if os.uname().sysname=='Darwin':
        rows=subprocess.check_output(['/usr/bin/vm_stat'],text=True)
        return int(re.search(r'page size of (\d+)',rows).group(1))*int(re.search(r'Pages free:\s+(\d+)',rows).group(1))
    raise RuntimeError('resident resource accounting unsupported')

def cpu_capacity(maximum=3):
    # The history runner already has an ordinary maximum of three. Respect
    # actual affinity and the inherited cgroup quota, not nominal host cores.
    cap=min(maximum,len(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else (os.cpu_count() or 1))
    if Path('/proc/self/cgroup').is_file():
        try:
            member=next(x.split(':',2)[2] for x in Path('/proc/self/cgroup').read_text().splitlines() if x.startswith('0::'))
            base=Path('/sys/fs/cgroup');leaf=base/member.lstrip('/')
            for folder in (leaf,*leaf.parents):
                if folder!=base and base not in folder.parents:break
                p=folder/'cpu.max'
                if p.is_file():
                    quota,period=p.read_text().split()
                    if quota!='max':cap=min(cap,max(1,int(quota)//int(period)))
        except (OSError,ValueError,StopIteration):cap=min(cap,2)
    return max(1,cap)

def admitted_slots(limit,available,rss,count,observed):
    # Initial conservative 2GiB per worker; only after each live worker has
    # finished two actual A/B calls and been sampled can observed private
    # RSS (including ordinary comparison children) justify an extra slot.
    # The original hard 5/4 GiB guard
    # remains unchanged and kills owned workers on actual excess.
    reserve=2*1024**3 if not observed else max(2*1024**3,(max(observed)*5+3)//4+256*1024**2)
    headroom=max(0,min(CAP-rss,available-FLOOR))
    ceiling=limit if observed else min(limit,max(2,count))
    return min(ceiling,count+headroom//reserve),reserve


def imports(setup,allowed=None):
    obj=json.loads(setup.read_bytes());paths=set()
    for entry in obj['importArts'].values():
        require(isinstance(entry,list) and len(entry) in (1,2) and isinstance(entry[0],list) and 1<=len(entry[0])<=3 and (len(entry)==1 or isinstance(entry[1],list) and len(entry[1])<=2),'unknown pinned ImportArtifacts shape')
        for group in entry:
            for name in group:
                require(isinstance(name,str),'invalid import path')
                p=Path(name);require(p.is_absolute() and p.resolve(strict=True)==p and p.is_file() and not p.is_symlink(),'noncanonical import region')
                paths.add(p)
    for name in obj['dynlibs']:
        p=Path(name);require(p.is_absolute() and p.resolve(strict=True)==p and p.is_file() and not p.is_symlink(),'noncanonical imported library');paths.add(p)
    if allowed is not None:require(all(any(p.is_relative_to(root) for root in allowed) for p in paths),'import region outside reviewed workspace/toolchain')
    return paths

def outputs_for(root,source,setup,outputs):
    rel=source.relative_to(root);build=root/'.lake/build';expected={'-o':build/'lib/lean'/rel.with_suffix('.olean'),'-i':build/'lib/lean'/rel.with_suffix('.ilean'),'-c':build/'ir'/rel.with_suffix('.c')}
    if set(outputs)!=set(expected) or outputs!=expected or setup!=build/'ir'/rel.with_suffix('.setup.json'):return False
    # Lake creates the output parents; no symlink escape or unexpected path.
    return all(not p.exists() and p.parent.resolve(strict=True)==p.parent for p in expected.values()) and setup.resolve(strict=True)==setup

def wire(rc,stdout,stderr):return dict(rc=rc,stdout=stdout,stderr=stderr)

def read_request(stream):
    consumed=0
    def take(n):
        nonlocal consumed
        require(0<=n<=MAX_MESSAGE-consumed,'resident transport bound')
        raw=stream.read(n);require(len(raw)==n,'truncated resident transport');consumed+=n;return raw
    def u32():return struct.unpack('!I',take(4))[0]
    def string():return take(u32()).decode('utf-8','strict')
    require(take(4)==b'CRS1','invalid resident transport version');count=u32();require(0<count<=4096,'invalid compiler argument count')
    args=[string() for _ in range(count)];path=string();lean=string();require(all('\0' not in s for s in [*args,path,lean]),'NUL in compiler transport')
    return dict(argv=args,leanPath=path,lean=lean)

def response(result):
    if 'failure' in result:status=257;out=b'';err=('resident broker: '+str(result['failure'])+'\n').encode()
    elif result.get('ordinaryFallback') is True:status=256;out=err=b''
    else:status=result['rc'];out=result['stdout'];err=result['stderr'];require(type(status) is int and 0<=status<=255,'invalid compiler exit status')
    require(len(out)+len(err)<=16*1024**2,'resident diagnostic bound')
    return struct.pack('!III',status,len(out),len(err))+out+err

class Worker:
    def __init__(self,broker,key,path,lean_path):
        self.key=key;self.count=0;self.tested=set();self.busy=True;self.failed=False;self.path=path
        path.mkdir();self.err=(path/'stderr').open('wb')
        self.proc=subprocess.Popen([broker.native,str(broker.lean.parent.parent),'--stream'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=self.err,env={**os.environ,'LEAN_PATH':lean_path,'LEAN_NUM_THREADS':'1'})
    def request(self,req):
        require(self.count<BOUND and self.proc.poll() is None,'resident worker unavailable')
        self.proc.stdin.write(json.dumps(req,separators=(',',':')).encode()+b'\n');self.proc.stdin.flush()
        require(bool(select.select([self.proc.stdout],[],[],120)[0]),'resident response timeout')
        line=self.proc.stdout.readline(MAX_MESSAGE+1)
        require(len(line)<=MAX_MESSAGE and line.endswith(b'\n'),'missing resident compiler result')
        info=json.loads(line);require(info['source']==req['source'] and type(info['ok']) is bool and isinstance(info['phaseNs'],list),'invalid resident compiler result')
        self.count+=1;self.failed|=not info['ok'];return info
    def close(self):
        try:
            try:self.proc.stdin.close()
            except BrokenPipeError:pass
            try:rc=self.proc.wait(timeout=10)
            except subprocess.TimeoutExpired:self.proc.kill();self.proc.wait();raise RuntimeError('resident worker failed to close')
            require(rc==(1 if self.failed else 0),'resident worker exit mismatch')
        finally:
            self.proc.stdout.close();self.err.close()

class Broker:
    def __init__(self,job,policy):
        self.job=job;self.policy=policy;self.root=Path(policy['root']);self.lean=Path(policy['lean']);self.native=policy['resident']['native'];self.native_sha=policy['resident']['sha'];self.limit=policy['resident']['workers'];require(type(self.limit) is int and 1<=self.limit<=6,'invalid resident worker bound');self.native_receipt=compiler.bind(Path(self.native));self.lean_receipt=compiler.bind(self.lean);require(self.native_receipt['sha']==self.native_sha and self.lean_receipt['sha']==policy['lean_sha'],'native/compiler identity drift')
        self.relay=Path(policy['resident']['relay']);self.relay_receipt=compiler.bind(self.relay);require(self.relay_receipt['sha']==policy['resident']['relay_sha'],'reviewed relay identity drift')
        self.initial_available=available_bytes();require(self.initial_available>=2*FLOOR,'insufficient initial available memory');self.cv=threading.Condition();self.workers=[];self.regions={};self.names=set();self.failed=None;self.serial=0;self.stop=threading.Event();self.peak=0;self.minimum=self.initial_available;self.worker_peaks={};self.baseline_peaks={};self.baselines={};self.peak_native=0;self.peak_baseline=0;self.admitted,self.reserve=admitted_slots(self.limit,self.initial_available,0,0,[]);self.max_active=0;self.admission=[dict(slots=self.admitted,reserve=self.reserve,available=self.initial_available,rss=0)]
        self.watch=threading.Thread(target=self.monitor,daemon=True);self.watch.start()
    def monitor(self):
        while not self.stop.wait(.1):
            try:
                with self.cv:
                    native_pids=[w.proc.pid for w in self.workers if w.proc.poll() is None];baseline_pids=list(self.baselines);pids=native_pids+baseline_pids
                if not pids:continue
                p=subprocess.run(['ps','-o','pid=,rss=','-p',','.join(map(str,pids))],capture_output=True,text=True)
                rows={int(a):int(b)*1024 for line in p.stdout.splitlines() if len(line.split())==2 for a,b in [line.split()] if a.isdigit() and b.isdigit()};rss=sum(rows.values());available=available_bytes()
                if rss>CAP or available<FLOOR:raise RuntimeError('resident native resource guard')
                with self.cv:
                    known={w.proc.pid:w.proc for w in self.workers};known.update({pid:p for pid,(p,_) in self.baselines.items()})
                    require(all(pid in rows or pid not in known or known[pid].poll() is not None for pid in pids),'resident process RSS unavailable')
                    self.peak=max(self.peak,rss);self.peak_native=max(self.peak_native,sum(rows.get(p,0) for p in native_pids));self.peak_baseline=max(self.peak_baseline,sum(rows.get(p,0) for p in baseline_pids));self.minimum=min(self.minimum,available);self.max_active=max(self.max_active,len(native_pids))
                    for pid,(_,name) in self.baselines.items():
                        if pid in rows:self.baseline_peaks[name]=max(self.baseline_peaks.get(name,0),rows[pid])
                    for w in self.workers:
                        if w.proc.pid in rows:self.worker_peaks[w.path.name]=max(self.worker_peaks.get(w.path.name,0),rows[w.proc.pid])
                    warm=bool(self.workers) and all(w.count>=2 and w.path.name in self.worker_peaks for w in self.workers)
                    observed=[v+max(self.baseline_peaks.values(),default=0) for v in self.worker_peaks.values()] if warm else []
                    admitted,reserve=admitted_slots(self.limit,available,rss,len(self.workers),observed)
                    if admitted!=self.admitted or reserve!=self.reserve:
                        self.admitted,self.reserve=admitted,reserve;self.admission.append(dict(slots=admitted,reserve=reserve,available=available,rss=rss));self.cv.notify_all()
            except Exception as exc:
                with self.cv:
                    self.failed=str(exc)
                    for w in self.workers:
                        if w.proc.poll() is None:w.proc.terminate()
                    for proc,_ in self.baselines.values():
                        if proc.poll() is None:proc.terminate()
                    self.cv.notify_all()
                return
    def authenticate(self,paths):
        with self.cv:
            for p in paths:
                if p not in self.regions:self.regions[p]=compiler.bind(p)
                else:require(list(compiler.statkey(p))==self.regions[p]['stat'],'import changed during resident job')
    def acquire(self,key,lean_path):
        with self.cv:
            while True:
                require(self.failed is None,self.failed)
                for w in self.workers:
                    if w.key==key and not w.busy and w.count<BOUND:w.busy=True;return w
                if len(self.workers)<self.admitted:break
                idle=next((w for w in self.workers if not w.busy),None)
                if idle is not None:idle.close();self.workers.remove(idle);break
                self.cv.wait()
            require(available_bytes()>=FLOOR+self.reserve,'resident worker admission headroom changed')
            self.serial+=1;w=Worker(self,key,self.job/f'resident-worker-{self.serial}',lean_path);self.workers.append(w);return w
    def release(self,w):
        with self.cv:
            try:
                if w.count>=BOUND:w.close();self.workers.remove(w)
                else:w.busy=False
            except Exception as exc:self.failed=str(exc);raise
            finally:self.cv.notify_all()
    def invoke(self,obj):
        entered=time.monotonic()
        require(set(obj)=={'argv','leanPath','lean'} and obj['lean']==str(self.lean) and isinstance(obj['argv'],list) and all(isinstance(x,str) for x in obj['argv']) and isinstance(obj['leanPath'],str),'invalid compiler request')
        args=obj['argv'];lean_path=obj['leanPath']
        require(list(compiler.statkey(self.relay))==self.relay_receipt['stat'] and list(compiler.statkey(self.lean))==self.lean_receipt['stat'],'reviewed relay/compiler identity drift')
        try:entry=compiler.resolve_context(args,self.policy,self.root,lean_path)
        except (ValueError,KeyError,TypeError,OSError):entry=None
        if entry is None:return dict(ordinaryFallback=True)
        source,setup,name,outputs,key=entry
        if not outputs_for(self.root,source,setup,outputs):return dict(ordinaryFallback=True)
        flags=args[:args.index('-o')-1]
        if not all(v.startswith('-D') and '=' in v[2:] for v in flags):return dict(ordinaryFallback=True)
        paths=imports(setup,[self.root/'.lake/build',self.root/'.lake/packages',self.lean.parent.parent/'lib']);self.authenticate(paths);setup_receipt=compiler.bind(setup);source_sha=compiler.h(source)
        require(source_sha==self.policy['sources'][str(source)] and list(compiler.statkey(Path(self.native)))==self.native_receipt['stat'] and list(compiler.statkey(self.lean))==self.lean_receipt['stat'],'source or compiler changed')
        with self.cv:
            require(name not in self.names,'duplicate actual compiler request');self.names.add(name)
        queued=time.monotonic();w=self.acquire(key,lean_path);acquired=time.monotonic()
        try:
            pre=time.monotonic();require(compiler.resolve_context(args,self.policy,self.root,lean_path)==entry,'actual compiler call changed while queued');self.authenticate(paths);before_seconds=time.monotonic()-pre
            trial=self.policy['ab'] or len(w.tested)<2
            temp=self.job/('resident-result-'+compiler.sig(name));temp.mkdir();stdout=temp/'stdout';stderr=temp/'stderr';records=[]
            def record(label,start,actual,sout,serr):
                end=time.monotonic();artifacts={k:dict(bytes=p.stat().st_size,sha=compiler.h(p)) for k,p in actual.items()};return dict(label=label,seconds=end-start,outputSeconds=time.monotonic()-end,artifacts=artifacts,stdout=compiler.hashlib.sha256(sout).hexdigest(),stderr=compiler.hashlib.sha256(serr).hexdigest())
            if trial:
                baseline=temp/'ordinary';baseline.mkdir();ordinary={k:baseline/p.name for k,p in outputs.items()};a=list(args)
                for k,p in ordinary.items():a[a.index(k)+1]=str(p)
                start=time.monotonic()
                with self.cv:
                    require(self.failed is None,self.failed)
                    p=subprocess.Popen([str(self.lean),*a],stdout=subprocess.PIPE,stderr=subprocess.PIPE,env={**os.environ,'LEAN_PATH':lean_path,'LEAN_NUM_THREADS':'1'})
                    self.baselines[p.pid]=(p,name)
                try:
                    try:sout,serr=p.communicate(timeout=120)
                    except subprocess.TimeoutExpired:p.kill();p.communicate();raise RuntimeError('ordinary comparison timed out')
                finally:
                    with self.cv:self.baselines.pop(p.pid,None)
                require(self.failed is None,self.failed)
                if p.returncode:return wire(p.returncode,sout,serr)
                records.append(record('ordinary',start,ordinary,sout,serr))
            req=dict(source=str(source),setup=str(setup),olean=str(outputs['-o']),ilean=str(outputs['-i']),c=str(outputs['-c']),stdout=str(stdout),stderr=str(stderr),options=[v[2:] for v in flags])
            start=time.monotonic();info=w.request(req);sout=stdout.read_bytes();serr=stderr.read_bytes()
            if not info['ok']:return wire(1,sout,serr)
            records.append(record('resident',start,outputs,sout,serr))
            if trial:require(compiler.same(records[0],records[-1]),'resident compiler artifacts or diagnostics differed');w.tested.add(name)
            post=time.monotonic();self.authenticate(paths);require(compiler.bind(setup)==setup_receipt and compiler.h(source)==source_sha,'source/setup changed during call');after_seconds=time.monotonic()-post
            adapter=dict(context=queued-entered,queue=acquired-queued,beforeLoad=before_seconds,afterLoad=after_seconds,outputs=sum(r['outputSeconds'] for r in records));adapter['other']=max(0,time.monotonic()-entered-sum(adapter.values())-sum(r['seconds'] for r in records))
            compiler.put(self.job/(compiler.sig(name)+'.record.json'),dict(module=name,key=key,argv=args,source=source_sha,setup=setup_receipt,records=records,adapterSeconds=adapter,phaseNs=info['phaseNs']))
            return wire(0,sout,serr)
        except Exception as exc:
            with self.cv:self.failed=str(exc);self.cv.notify_all()
            raise
        finally:self.release(w)
    def close(self):
        self.stop.set();self.watch.join()
        errors=[]
        if self.baselines:
            errors.append('ordinary comparison process still active at close')
            for proc,_ in self.baselines.values():
                if proc.poll() is None:proc.terminate()
        for w in self.workers:
            try:w.close()
            except Exception as exc:errors.append(str(exc))
        require(self.failed is None and not errors,self.failed or '; '.join(errors))
        require(all(compiler.bind(p)==receipt for p,receipt in self.regions.items()),'resident imported bytes changed during job')
        require(compiler.bind(Path(self.native))==self.native_receipt and compiler.bind(self.lean)==self.lean_receipt and compiler.bind(self.relay)==self.relay_receipt,'resident native/compiler/relay changed')
    def measurements(self):
        return dict(requested_max=self.limit,worker_spawns=self.serial,maximum_sampled_workers=self.max_active,peak_combined_rss_bytes=self.peak,peak_native_rss_bytes=self.peak_native,peak_ordinary_comparison_rss_bytes=self.peak_baseline,minimum_available_bytes=self.minimum,worker_peaks=self.worker_peaks,ordinary_comparison_peaks=self.baseline_peaks,admission=self.admission,cpu_capacity=cpu_capacity())

@contextmanager
def serve(job,policy):
    broker=Broker(job,policy)
    class Handler(socketserver.StreamRequestHandler):
        def handle(self):
            try:
                self.connection.settimeout(130);result=broker.invoke(read_request(self.rfile))
            except Exception as exc:result={'failure':str(exc)}
            self.wfile.write(response(result))
    class Server(socketserver.ThreadingUnixStreamServer):daemon_threads=False
    sock=job/'resident.sock';server=Server(str(sock),Handler);os.chmod(sock,0o600);thread=threading.Thread(target=server.serve_forever,daemon=True);thread.start()
    try:yield broker
    finally:
        server.shutdown();server.server_close();thread.join();sock.unlink();broker.close()
