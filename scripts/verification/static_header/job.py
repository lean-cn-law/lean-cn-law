"""Single trusted, disposable POSIX CI workspace. No external snapshots."""
import os,sys,tempfile,subprocess as sp,json,hashlib,shutil,uuid,time
from pathlib import Path as P
from contextlib import contextmanager
def check(ok,msg):
    if not ok:raise RuntimeError(msg)
def h(f):
    with P(f).open('rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()
def fingerprint(o):return hashlib.sha256(json.dumps(o,sort_keys=True).encode()).hexdigest()
def command(*args,**kw):return sp.run(args,check=True,**kw)
def git(*args):return sp.check_output(['git','--no-optional-locks',*args])
root=P.cwd().resolve()
tools=P(__file__).parent.resolve()
def trusted_trial_context(env):
    # Re-use the existing protected-main resolver; a missing environment pin
    # is not an approval or a guessed first parent.
    sys.path.insert(0,str(root/'scripts'))
    import legacy_import_baseline as baseline
    check(env.get('GITHUB_ACTIONS')=='true' and env.get('GITHUB_EVENT_NAME')=='workflow_dispatch'
          and env.get('APPROVED_STATIC_HEADER_SHA')==env.get('GITHUB_SHA')
          and env.get('GITHUB_REPOSITORY')==baseline.OFFICIAL_REPO
          and baseline.official_ci_root(root,env),'not a reviewed disposable dispatch')
    ctx=baseline.context_for_run(root,env)
    if ctx is None:
        ctx=baseline.prepare_ci(root,env)
    check(ctx is not None and ctx['candidate']==env.get('GITHUB_SHA')
          and ctx['trustedRef']==baseline.MAIN,'no verified protected main base')
    check(baseline.verify_context(ctx,dict(env,**{baseline.PIN:ctx['base']}))==ctx,
          'protected base is no longer valid')
    return ctx

def manifest():
    # Never seal generated/modified working sources as reviewed committed input.
    # Reports and temporary ignored artifacts are not inputs to this snapshot.
    inputs=['*.lean','lean-toolchain','lake-manifest.json','lakefile.toml']
    check(sp.run(['git','diff','--quiet','HEAD','--',*inputs]).returncode==0,
          'tracked Lean/config source drift')
    check(not git('ls-files','--others','--exclude-standard','-z','--','*.lean'),
          'untracked Lean source in trial checkout')
    paths=[root/os.fsdecode(p) for p in git('ls-files','-z','--','*.lean','lean-toolchain','lake-manifest.json','lakefile.toml').split(b'\0') if p]
    check(all(f.is_file() and f.resolve()==f and '\n' not in str(f) and '\r' not in str(f) for f in paths),'non-canonical input')
    return {str(f):h(f) for f in [*paths,tools/'compiler.py',tools/'job.py',tools/'controls.py',tools/'native_controls.py']}
def main():
    check(os.name=='posix' and sys.version_info>=(3,11),'POSIX CI, Python >=3.11')
    check(not any(os.getenv(k) for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_OPTS','STATIC_JOB')),'start from clean shell')
    t0=time.monotonic()
    files=manifest()
    seal=fingerprint(files)
    if len(sys.argv)==1:
        print(seal);return
    check(len(sys.argv)==3 and sys.argv[1] in ('--ab','--group') and sys.argv[2]==seal,'trusted source digest required')
    check(os.getenv('CNLAW_DISPOSABLE_TRUSTED_JOB')=='1','use only a trusted disposable job')
    context=trusted_trial_context(os.environ)
    print('Verified protected trial base',context['base'],'candidate',context['candidate'],flush=True)
    t1=time.monotonic()
    # Normal Lake preparation; no special flags on runtime, proof or legacy modules.
    preparation=['CnLawTools.HeaderCache.Detect','cnlaw-static-header']
    if sys.argv[1]=='--ab':
        # The independent native fixture has its own edition-family declaration.
        # Its import is deliberately not an author/compiler-Detect dependency.
        preparation.append('CnLaw.Kernel.Syntax.Source.EditionRegistry')
    command('lake','build',*preparation)
    if sys.argv[1]=='--ab':command('lake','env',sys.executable,tools/'native_controls.py')
    lean=P(sp.check_output(['lake','env','lean','--print-prefix'],text=True).strip())/'bin/lean'
    with tempfile.TemporaryDirectory(prefix='lean-local-') as temp:
        job=P(temp).resolve()
        env=dict(os.environ,STATIC_JOB=str(job))
        t2=time.monotonic()
        sys.path.insert(0,str(root/'scripts'))
        from verification.verify import project_lean_modules
        from lean_module_path import source_path_for_module
        targets={source_path_for_module(m).as_posix() for m in project_lean_modules()}
        possible=[str(P(path).relative_to(root).as_posix()) for path in files if P(path).is_relative_to(root) and str(P(path).relative_to(root).as_posix()) in targets and b'formalized_article' in P(path).read_bytes()]
        (job/'files').write_text('\n'.join(possible)+'\n')
        detect=job/'DetectDriver.lean'
        detect.write_text('import CnLawTools.HeaderCache.Detect\nopen Lean Elab Command\nrun_cmd CnLawTools.HeaderCache.detect\n')
        command('lake','env','lean','-j1','--root='+str(job),detect,env=env)
        chosen=json.loads((job/'selected.json').read_bytes())
        check(all(item['path'] in possible for item in chosen),'unscanned target')
        check(len(chosen)==len(set(x['path'] for x in chosen)),'duplicate source')
        check(all(type(x['headerBytes']) is int and 0<x['headerBytes']<=len((root/x['path']).read_bytes()) for x in chosen),'invalid parser byte extent')
        recognized=len(chosen)
        if not chosen:
            check(sys.argv[1]!='--ab','no actual eligible smoke inputs')
            print("no structurally eligible inputs; ordinary build only")
            return
        if sys.argv[1]=='--ab':
            # Bounded representative smoke, selected by actual native header
            # and corpus-independent source order, never by law/path list.
            groups={}
            for x in chosen:
                raw=(root/x['path']).read_bytes()[:x['headerBytes']]
                groups.setdefault(fingerprint([x['imports'],hashlib.sha256(raw).hexdigest()]),[]).append(x)
            biggest=max(groups.values(),key=len)
            check(len(biggest)>=3,'need three actual same-header smoke candidates')
            chosen=sorted(biggest,key=lambda x:x['path'])[:3]
        t3=time.monotonic()
        check(files==manifest(),'source change before launch')
        policy=dict(lean=str(lean),lean_sha=h(lean),root=str(root),job=fingerprint([seal,uuid.uuid4().hex]),ab=sys.argv[1]=="--ab",
                    headers={str(root/x['path']):dict(imports=x['imports'],headerBytes=x['headerBytes'],rawSHA=hashlib.sha256((root/x['path']).read_bytes()[:x['headerBytes']]).hexdigest()) for x in chosen},sources={str(root/x['path']):files[str(root/x['path'])] for x in chosen})
        (job/'policy.json').write_text(json.dumps(policy))
        (job/'names').write_text('\n'.join(k for k in (x['path'] for x in chosen))+'\n')
        shim=job/'compile'
        shutil.copyfile(tools/'compiler.py',shim);shim.chmod(0o700)
        check(h(shim)==files[str(tools/'compiler.py')],'compiler adapter changed')
        start=time.monotonic()
        # The workspace loader elaborates actual dependency lakefile.lean
        # configurations. It requires a native Lake-linked executable, not
        # the Lean command interpreter's inaccessible builtin initializer.
        native=root/'.lake/build/bin/cnlaw-static-header'
        check(native.is_file() and native.resolve()==native and os.access(native,os.X_OK),
              'missing native header verification driver')
        command('lake','env',native,shim,job/'names',sys.argv[1],env=env)
        elapsed=time.monotonic()-start
        check(files==manifest(),'source drift during build')
        reports=[json.loads(q.read_bytes()) for q in job.glob('*.record.json')]
        for q in job.glob('*/ready.json'):
            cert=json.loads(q.read_bytes())
            check(all(h(f)==info['sha'] for f,info in cert['imports'].items()),'dependency changed')
        groups=len(set(r['key'] for r in reports))
        phases={phase:sum(op['seconds'] for r in reports for op in r['records'] if op['label']==phase) for phase in ('ordinary','save','load')}
        end=time.monotonic()
        print(json.dumps(dict(mode=sys.argv[1],recognized=recognized,targets=len(chosen),intercepted=len(reports),groups=groups,
            unmeasured=len(chosen)-len(reports),child_seconds=phases,wall_seconds=dict(input=t1-t0,
            dependencies=t2-t1,recognition=t3-t2,seal=start-t3,workspace=elapsed,
            recheck=end-start-elapsed,total=end-t0),source=seal,measured=reports)))
        if sys.argv[1]=='--ab':
            check(len(reports)==len(chosen) and groups==1,'need all three real same-setup compiler calls; ordinary Lake hits are not measurements')
    # Original verification continues independently in CI.
if __name__=='__main__':main()
