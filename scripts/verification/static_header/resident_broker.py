"""Private same-job native compiler broker. Lake owns every real elabArts output/trace.
No external cache, snapshot, receipt, or alternate author parser is accepted.
Only the existing exact source/setup eligibility check can dispatch a resident call.
"""
from contextlib import contextmanager
from pathlib import Path
import collections, json, os, re, select, socketserver, stat, struct, subprocess, threading, time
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


def imports(setup,allowed=None,descriptor=None):
    obj=json.loads(setup.read_bytes()) if descriptor is None else descriptor;paths=set()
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

def file_identity(path):
    s=os.lstat(path);require(stat.S_ISREG(s.st_mode),'nonregular imported region')
    return (s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode)

def directory_identity(path):
    s=os.lstat(path);require(stat.S_ISDIR(s.st_mode),'noncanonical import ancestor')
    # Lake may create other files in this directory. Its inode/device/mode
    # and the absence of links are the relevant path identity, not mtime.
    return (s.st_dev,s.st_ino,s.st_mode)

def digest_region(path,identity):
    # Open the exact regular file without following a replacement symlink.
    def from_stat(s):return (s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode)
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW),'rb') as stream:
        require(from_stat(os.fstat(stream.fileno()))==identity,'import region replaced before digest')
        sha=compiler.hashlib.file_digest(stream,'sha256').hexdigest()
        require(from_stat(os.fstat(stream.fileno()))==identity and file_identity(path)==identity,'import region changed during digest')
    return dict(sha=sha,stat=list(identity[:5]))

class RegionLedger:
    """Same-job immutable validation plan, not a cache of legal meanings.
    One full canonical validation per identical actual import descriptor;
    every request still checks exact regular-file/ancestor identities and
    the job closes with full content rehashes. Never reuse a changed path.
    """
    def __init__(self,allowed):
        self.allowed=allowed;self.plans={};self.regions={};self.directories={};self.metrics=collections.Counter()
    def prepare(self,descriptor):
        encoded=json.dumps(descriptor,sort_keys=True,separators=(',',':'))
        key=compiler.hashlib.sha256(encoded.encode()).hexdigest()
        if key in self.plans:
            self.metrics['descriptor_hits']+=1
            plan=self.plans[key];require(plan[0]==encoded,'import descriptor collision')
        else:
            self.metrics['descriptor_misses']+=1
            paths=tuple(sorted(imports(None,self.allowed,descriptor)));dirs=tuple(sorted({q for p in paths for q in p.parents}))
            self.metrics['canonical_region_checks']+=len(paths)
            for q in dirs:
                identity=directory_identity(q)
                if q in self.directories:require(self.directories[q]==identity,'import ancestor changed during job')
                else:self.directories[q]=identity
            for p in paths:
                identity=file_identity(p)
                if p in self.regions:require(self.regions[p][0]==identity,'import region changed during job')
                else:
                    receipt=digest_region(p,identity)
                    self.regions[p]=(identity,receipt);self.metrics['initial_region_hashes']+=1
            plan=(encoded,paths,dirs);self.plans[key]=plan
        self.authenticate(plan)
        return plan
    def authenticate(self,plan):
        _,paths,dirs=plan
        for q in dirs:
            require(directory_identity(q)==self.directories[q],'import ancestor changed during resident job')
            self.metrics['directory_identity_checks']+=1
        for p in paths:
            require(file_identity(p)==self.regions[p][0],'import changed during resident job')
            self.metrics['file_identity_checks']+=1
    def finish(self):
        for q,identity in self.directories.items():require(directory_identity(q)==identity,'import ancestor changed before final digest')
        for p,(identity,receipt) in self.regions.items():
            require(file_identity(p)==identity and digest_region(p,identity)==receipt,'resident imported bytes changed during job')
            self.metrics['final_region_hashes']+=1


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
    def __init__(self,broker,key,path,lean_path,cohort):
        self.key=key;self.cohort=cohort;self.count=0;self.assigned=0;self.tested=set();self.busy=True;self.failed=False;self.path=path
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
        self.initial_available=available_bytes();require(self.initial_available>=2*FLOOR,'insufficient initial available memory');self.cv=threading.Condition();self.workers=[];self.names=set();self.ledger=RegionLedger([self.root/'.lake/build',self.root/'.lake/packages',self.lean.parent.parent/'lib']);self.region_lock=threading.Lock();require(set(policy['headers'])==set(policy['sources']),'reviewed source/header roster differs');self.cohort_by_source={p:compiler.sig(compiler.header_reuse_key(header) if policy.get('trimmedHeaderReuse') is True else compiler.full_header_key(header)) for p,header in policy['headers'].items()};self.cohort_sizes=collections.Counter(self.cohort_by_source.values());self.cohort_assigned=collections.Counter();self.retirements=[];self.capacity_waits=0;self.failed=None;self.serial=0;self.stop=threading.Event();self.peak=0;self.minimum=self.initial_available;self.worker_peaks={};self.baseline_peaks={};self.baselines={};self.peak_native=0;self.peak_baseline=0;self.admitted,self.reserve=admitted_slots(self.limit,self.initial_available,0,0,[]);self.max_active=0;self.admission=[dict(slots=self.admitted,reserve=self.reserve,available=self.initial_available,rss=0)]
        self.shared=policy.get('sharedSourceSeal');self.shared_plan=None;self.shared_lock=threading.Lock()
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
    def remaining(self,cohort):
        return self.cohort_sizes[cohort]-self.cohort_assigned[cohort]
    def retire(self,w,reason):
        require(not w.busy and w.count<=w.assigned<=BOUND,'unsafe resident retirement')
        w.close();self.workers.remove(w)
        self.retirements.append(dict(worker=w.path.name,cohort=w.cohort,key=w.key,reason=reason,assigned=w.assigned,requests=w.count,ordinary_comparisons=len(w.tested),cohort_remaining=self.remaining(w.cohort)))
    def acquire(self,key,lean_path,cohort):
        waited=False
        with self.cv:
            while True:
                require(self.failed is None,self.failed)
                remaining=self.remaining(cohort);require(remaining>0,'resident request exceeds reviewed cohort')
                matching=[w for w in self.workers if w.key==key]
                require(all(w.cohort==cohort for w in matching),'inconsistent actual compiler cohort')
                idle=next((w for w in matching if not w.busy and w.assigned<BOUND),None)
                if idle is not None:
                    idle.busy=True;idle.assigned+=1;self.cohort_assigned[cohort]+=1;return idle
                # Remaining reviewed raw-header demand is an UPPER bound:
                # setup/flag changes can split actual keys or fall back, but
                # never permit actual-key reuse. If already leased compatible
                # workers have enough reserved capacity, wait rather than
                # import another header and repeat two genuine comparisons.
                capacity=sum(BOUND-w.assigned for w in matching)
                if matching and remaining<=capacity:
                    if not waited:self.capacity_waits+=1;waited=True
                    self.cv.wait();continue
                if len(self.workers)<self.admitted:break
                others=[w for w in self.workers if not w.busy]
                if others:
                    idle=min(others,key=lambda w:(self.remaining(w.cohort)>0,BOUND-w.assigned,w.path.name))
                    self.retire(idle,'different-key');break
                self.cv.wait()
            require(available_bytes()>=FLOOR+self.reserve,'resident worker admission headroom changed')
            self.serial+=1;w=Worker(self,key,self.job/f'resident-worker-{self.serial}',lean_path,cohort);w.assigned=1;self.cohort_assigned[cohort]+=1;self.workers.append(w);return w
    def release(self,w):
        with self.cv:
            try:
                require(w.count<=w.assigned<=BOUND,'resident reservation mismatch');w.busy=False
                if w.assigned>=BOUND:self.retire(w,'bound')
            except Exception as exc:self.failed=str(exc);raise
            finally:self.cv.notify_all()
    def shared_plan_for_request(self):
        if self.shared is None:return None
        from source_seal import verify_shared_scope
        with self.shared_lock:
            if self.shared_plan is None:
                actual=self.job/'actual-source-closure.json'
                require(actual.is_file() and not actual.is_symlink() and actual.resolve()==actual,
                        'missing actual Lake closure (must precede native requests)')
                self.shared_actual=json.loads(actual.read_bytes())
                self.shared_plan=verify_shared_scope(self.root,self.shared,self.shared_actual)
            return self.shared_plan
    def finish_shared(self):
        if self.shared is None:return
        from source_seal import verify_shared_scope, check_native_setup
        plan=self.shared_plan_for_request()
        actual=self.job/'actual-source-closure.json'
        require(actual.resolve(strict=True)==actual and json.loads(actual.read_bytes())==self.shared_actual,
                'Lake closure receipt changed')
        # Recheck every requested, including ordinary fallback sources.
        for name,relative in plan['requested'].items():
            setup=self.root/'.lake/build/ir'/Path(relative).with_suffix('.setup.json')
            require(setup.resolve(strict=True)==setup and setup.is_file(),'missing actual fallback setup')
            obj=json.loads(setup.read_bytes())
            require(not obj.get('isModule') and not obj.get('plugins') and not obj.get('imports'),
                    'unsupported setup for shared source seal')
            check_native_setup(plan,name,dict(importArts=obj['importArts'],dynlibs=obj['dynlibs']))
        require(verify_shared_scope(self.root,self.shared,self.shared_actual)==plan,'shared dependency source changed')
        self.shared_receipt=dict(candidate=plan['candidate'],requested=len(plan['requested']),
            sourceCount=len(plan['sources']),closureSHA=compiler.sig(self.shared_actual),
            sourceSHA=compiler.sig(plan['sources']))
    def invoke(self,obj):
        entered=time.monotonic()
        require(set(obj)=={'argv','leanPath','lean'} and obj['lean']==str(self.lean) and isinstance(obj['argv'],list) and all(isinstance(x,str) for x in obj['argv']) and isinstance(obj['leanPath'],str),'invalid compiler request')
        args=obj['argv'];lean_path=obj['leanPath']
        require(list(compiler.statkey(self.relay))==self.relay_receipt['stat'] and list(compiler.statkey(self.lean))==self.lean_receipt['stat'],'reviewed relay/compiler identity drift')
        capture={};resolve_start=time.monotonic()
        try:entry=compiler.resolve_context(args,self.policy,self.root,lean_path,capture)
        except (ValueError,KeyError,TypeError,OSError):entry=None
        resolve_seconds=time.monotonic()-resolve_start
        if entry is None:return dict(ordinaryFallback=True)
        source,setup,name,outputs,key=entry
        if not outputs_for(self.root,source,setup,outputs):return dict(ordinaryFallback=True)
        flags=args[:args.index('-o')-1]
        if not all(v.startswith('-D') and '=' in v[2:] for v in flags):return dict(ordinaryFallback=True)
        if self.shared is not None:
            from source_seal import check_native_setup
            check_native_setup(self.shared_plan_for_request(),name,capture['descriptor'])
        auth_start=time.monotonic()
        with self.region_lock:plan=self.ledger.prepare(capture['descriptor'])
        auth_seconds=time.monotonic()-auth_start;setup_receipt=capture['setup'];source_sha=capture['source'];cohort=self.cohort_by_source[str(source)]
        require(source_sha==self.policy['sources'][str(source)] and list(compiler.statkey(Path(self.native)))==self.native_receipt['stat'] and list(compiler.statkey(self.lean))==self.lean_receipt['stat'],'source or compiler changed')
        with self.cv:
            require(name not in self.names,'duplicate actual compiler request');self.names.add(name)
        queued=time.monotonic();w=self.acquire(key,lean_path,cohort);acquired=time.monotonic()
        try:
            pre=time.monotonic();fresh={};require(compiler.resolve_context(args,self.policy,self.root,lean_path,fresh)==entry and fresh==capture,'actual compiler call changed while queued')
            with self.region_lock:self.ledger.authenticate(plan)
            before_seconds=time.monotonic()-pre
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
            post=time.monotonic()
            with self.region_lock:self.ledger.authenticate(plan)
            require(setup.resolve(strict=True)==setup and not setup.is_symlink() and compiler.bind(setup)==setup_receipt and source.resolve(strict=True)==source and compiler.h(source)==source_sha,'source/setup changed during call');after_seconds=time.monotonic()-post
            adapter=dict(context=queued-entered,queue=acquired-queued,beforeLoad=before_seconds,afterLoad=after_seconds,outputs=sum(r['outputSeconds'] for r in records));adapter['other']=max(0,time.monotonic()-entered-sum(adapter.values())-sum(r['seconds'] for r in records))
            row=dict(module=name,key=key,argv=args,source=source_sha,setup=setup_receipt,records=records,adapterSeconds=adapter,phaseNs=info['phaseNs'],contextSeconds=dict(resolve=resolve_seconds,region_prepare=auth_seconds,other=max(0,queued-entered-resolve_seconds-auth_seconds)))
            if self.policy.get('profileQualification') is True:row['profileLeanPath']=lean_path
            compiler.put(self.job/(compiler.sig(name)+'.record.json'),row)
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
        for w in list(self.workers):
            try:self.retire(w,'complete')
            except Exception as exc:errors.append(str(exc))
        require(self.failed is None and not errors,self.failed or '; '.join(errors))
        self.ledger.finish()
        self.finish_shared()
        require(compiler.bind(Path(self.native))==self.native_receipt and compiler.bind(self.lean)==self.lean_receipt and compiler.bind(self.relay)==self.relay_receipt,'resident native/compiler/relay changed')
    def measurements(self):
        result=dict(requested_max=self.limit,worker_spawns=self.serial,maximum_sampled_workers=self.max_active,peak_combined_rss_bytes=self.peak,peak_native_rss_bytes=self.peak_native,peak_ordinary_comparison_rss_bytes=self.peak_baseline,minimum_available_bytes=self.minimum,worker_peaks=self.worker_peaks,ordinary_comparison_peaks=self.baseline_peaks,admission=self.admission,cpu_capacity=cpu_capacity(),capacity_waits=self.capacity_waits,cohort_sizes=dict(self.cohort_sizes),cohort_assigned=dict(self.cohort_assigned),worker_retirements=self.retirements,region_validation=dict(self.ledger.metrics))
        if self.shared is not None:result['sharedSourceClosure']=self.shared_receipt
        return result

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
