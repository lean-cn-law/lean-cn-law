#!/usr/bin/env python3
"""Private opt-in Lake compiler adapter, for a single trusted POSIX job only."""
import os,sys,subprocess as sp,json,hashlib,time,fcntl,stat
from pathlib import Path as P

def h(f):
    with P(f).open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()
def sig(obj):
    return hashlib.sha256(json.dumps(obj,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def put(path,data):
    tmp=path.with_suffix('.part')
    tmp.write_text(json.dumps(data,sort_keys=True))
    tmp.replace(path)
def get(f):return json.loads(f.read_bytes())
def require(flag,msg):
    if not flag:raise RuntimeError(msg)
def ordinary():
    os.execv(lean,[lean,*args])
def statkey(f):
    v=f.stat()
    return v.st_dev,v.st_ino,v.st_size,v.st_mtime_ns,v.st_ctime_ns
def measure(label,extra):
    start=time.monotonic()
    out=sp.run([lean,*args,*extra],capture_output=True)
    elapsed=time.monotonic()-start
    if out.returncode:
        sys.stdout.buffer.write(out.stdout);sys.stderr.buffer.write(out.stderr)
        sys.exit(out.returncode)
    artefacts={flag:dict(bytes=f.stat().st_size,sha=h(f)) for flag,f in outputs.items()}
    return dict(label=label,seconds=elapsed,outputSeconds=time.monotonic()-start-elapsed,artifacts=artefacts,
                stdout=hashlib.sha256(out.stdout).hexdigest(),stderr=hashlib.sha256(out.stderr).hexdigest()),out
def trial_needed(ab, initial, seal):
    if ab or initial:
        return True
    names=seal.get('testedNames')
    require(isinstance(names,list) and all(isinstance(n,str) and n for n in names) and
            len(set(names))==len(names),'invalid local cross-file receipt')
    return len(names)<2


def same(a,b):
    return all(a[k]==b[k] for k in ['artifacts','stdout','stderr'])
def bind(f):
    return dict(sha=h(f),stat=list(statkey(f)))
def clean(path):
    return path.is_file() and not path.is_symlink() and path.stat().st_uid==os.getuid()
def verify_header(r):
    require(r['key']==key and r['job']==policy['job'],'header identity')
    for f in [snap,dep]:
        require(clean(f) and bind(f)==r['files'][str(f)],'snapshot integrity')
    for path,record in r['imports'].items():
        require(list(statkey(P(path)))==record['stat'],'dependency changed during private job')
    return r
def reader_trial(ab,seal,unlock):
    """Called under writer lock. Only a published, qualified cohort is immutable."""
    trial=trial_needed(ab,seal is None,seal)
    if trial:
        if seal is not None:
            verify_header(seal)
    else:
        # Publication uses atomic rename; after two distinct successes no
        # group-mode worker can change this cohort. Never wait behind another
        # reader's digest. The full integrity check still precedes --incr-load.
        unlock()
    return trial

def full_header_key(header):
    return dict(imports=header["imports"],headerBytes=header["headerBytes"],rawSHA=header["rawSHA"])

def header_reuse_key(header):
    # Actual full source/header is still authenticated by resolve_context.
    # Only parsed trailing ASCII whitespace can share a different extent.
    # Older exact-header controls have no trimmed receipt and stay exact.
    if 'reuseBytes' not in header and 'reuseSHA' not in header:
        return dict(imports=header['imports'],bytes=header['headerBytes'],sha=header['rawSHA'])
    n=header['reuseBytes'];m=header['headerBytes'];h=header['reuseSHA']
    require(type(n) is int and type(m) is int and 0<n<=m and isinstance(h,str) and len(h)==64,
            'invalid parsed header reuse receipt')
    return dict(imports=header['imports'],bytes=n,sha=h)

def verified_header_reuse(raw,header):
    key=header_reuse_key(header)
    n=header['headerBytes'];reuse=key['bytes']
    if type(n) is not int or not 0<reuse<=n<=len(raw):return None
    # No source/comment/docstring/option bytes are discarded by the host.
    if hashlib.sha256(raw[:n]).hexdigest()!=header['rawSHA']:return None
    if any(c not in b' \t\r\n' for c in raw[reuse:n]):return None
    if hashlib.sha256(raw[:reuse]).hexdigest()!=key['sha']:return None
    return key

def resolve_context(args,policy,root,lean_path,capture=None):
    if '--setup' not in args or '--json' not in args or args[-3]!='--setup':return
    if any(x.startswith(('--incr','--plugin','--run')) for x in args):return
    candidates=[P(x).resolve() for x in args if x.endswith('.lean')]
    if len(candidates)!=1:return
    source=candidates[0]
    src=policy['sources'].get(str(source))
    if not src:return
    raw=source.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=src:return
    setupfile=P(args[-2])
    if capture is None:setup=get(setupfile)
    else:
        # The resident broker receives the exact bytes that determine both
        # its complete compiler key and the authenticated import-region plan.
        # No second read can accidentally describe a different ModuleSetup.
        expected=root/'.lake/build/ir'/source.relative_to(root).with_suffix('.setup.json')
        if setupfile!=expected or setupfile.resolve(strict=True)!=setupfile:return
        with os.fdopen(os.open(setupfile,os.O_RDONLY|os.O_NOFOLLOW),'rb') as stream:
            st=os.fstat(stream.fileno());require(stat.S_ISREG(st.st_mode),'actual setup is not a regular file');before=[st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns]
            setup_raw=stream.read();after=os.fstat(stream.fileno());require(before==[after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns],'actual setup changed while reading')
        require(before==list(statkey(setupfile)) and setupfile.resolve(strict=True)==setupfile,'actual setup path changed while reading')
        setup=json.loads(setup_raw)
    required={'name','isModule','importArts','dynlibs','plugins','options'}
    if required-set(setup) or set(setup)-(required|{'package','imports'}):return
    # No custom plugins in v1. A changed argument or import group cannot hit.
    if setup.get('plugins') or setup.get('isModule') or setup.get('imports'):return
    name=setup.pop('name',None)
    if not isinstance(name,str):return
    if str(root/'scripts') not in sys.path:sys.path.insert(0,str(root/'scripts'))
    from lean_module_path import source_path_for_module
    if source_path_for_module(name).as_posix()!=source.relative_to(root).as_posix():return
    if not all(x in args for x in ['-o','-i','-c']):return
    outputs={k:P(args[args.index(k)+1]).resolve() for k in ['-o','-i','-c','-b'] if k in args}
    if not all(f.is_relative_to(root/'.lake/build') for f in outputs.values()):return
    if any(f.exists() for f in outputs.values()):return
    pos=args.index('-o')
    flags=args[:pos-1]
    if P(args[pos-1]).resolve()!=source:return
    tail=[v for flag in outputs for v in (flag,args[args.index(flag)+1])]
    if args[pos:-3]!=tail:return
    libs={str(P(s).resolve()):bind(P(s)) for s in setup.get('dynlibs',[])}
    header=policy['headers'][str(source)]
    reuse=verified_header_reuse(raw,header)
    if reuse is None:return
    # Only the resident frontend has the explicit native unsetTrailing guard.
    header_key=reuse if policy.get('trimmedHeaderReuse') is True and 'resident' in policy else full_header_key(header)
    key=sig(dict(header=header_key,lean=policy['lean_sha'],job=policy['job'],setup=setup,flags=flags,
                 targets=list(outputs),libs=libs,path=lean_path,root=str(root)))
    if capture is not None:
        capture.update(source=src,setup=dict(sha=hashlib.sha256(setup_raw).hexdigest(),stat=before),
                       descriptor=dict(importArts=setup['importArts'],dynlibs=setup['dynlibs']))
    return source,setupfile,name,outputs,key
def context():
    return resolve_context(args,policy,root,os.environ.get('LEAN_PATH'))

if __name__=='__main__':
    entered=time.monotonic()
    job=P(os.environ['STATIC_JOB'])
    require(job.is_absolute() and not job.is_symlink() and job.stat().st_uid==os.getuid() and not job.stat().st_mode&0o077,'not a private job')
    policy=get(job/'policy.json');lean=policy['lean'];root=P(policy['root']);args=sys.argv[1:]
    require(h(lean)==policy['lean_sha'],'compiler changed')
    require(policy.get("resident") is None,"resident job requires reviewed native relay")
    try:entry=context()
    except (ValueError,KeyError,TypeError,OSError):entry=None
    if entry is None:ordinary()
    source,setupfile,name,outputs,key=entry
    queued=time.monotonic()
    with (job/'worker.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        acquired=time.monotonic()
        before=bind(setupfile)
        require(context()==entry,'input changed waiting for slot')
        group=job/key;group.mkdir(exist_ok=True,mode=0o700)
        snap=group/'header.snap';dep=group/'header.snap.deps';stamp=group/'ready.json'
        records=[]
        initial=not stamp.exists()
        # The first two *different* module names in every exact setup group
        # must prove cold-vs-load equality in this job. Only then amortize.
        seal=None if initial else get(stamp)
        trial=reader_trial(policy["ab"],seal,lambda:fcntl.flock(lock,fcntl.LOCK_UN))
        if trial:
            baseline,_=measure('ordinary',[])
            records.append(baseline)
        if initial:
            require(not snap.exists() and not dep.exists(),'incomplete header stage')
            created,result=measure('save',['--incr-header-save='+str(snap)])
            records.append(created)
            paths={P(path).resolve(strict=True) for item in get(dep) for path in item.values() if path}
            require(paths and all(clean(p) for p in [snap,dep]),'missing dependent regions')
            seal=dict(job=policy['job'],key=key,files={str(x):bind(x) for x in [snap,dep]},
                           imports={str(f):bind(f) for f in paths},testedNames=[])
            if trial:require(same(baseline,created),'save differed from original')
        # Never trust the mere presence of a receipt. Check both files
        # and every dependent region immediately before and after the load.
        pre=time.monotonic()
        verify_header(seal)
        preSeconds=time.monotonic()-pre
        loaded,result=measure('load',['--incr-load='+str(snap)])
        records.append(loaded)
        post=time.monotonic()
        verify_header(seal)
        postSeconds=time.monotonic()-post
        if trial:require(same(baseline,loaded),'snapshot outputs or diagnostics differ')
        require(before==bind(setupfile) and h(source)==policy['sources'][str(source)],'source/setup changed')
        if trial:
            if name not in seal['testedNames']:seal['testedNames'].append(name)
            verify_header(seal)
            put(stamp,seal)
        adapter=dict(context=queued-entered,queue=acquired-queued,
                     beforeLoad=preSeconds,afterLoad=postSeconds,
                     outputs=sum(r['outputSeconds'] for r in records))
        adapter['other']=time.monotonic()-entered-sum(adapter.values())-sum(r['seconds'] for r in records)
        put(job/(sig(name)+'.record.json'),dict(module=name,key=key,argv=args,source=h(source),setup=before,records=records,adapterSeconds=adapter))
        sys.stdout.buffer.write(result.stdout);sys.stderr.buffer.write(result.stderr)
