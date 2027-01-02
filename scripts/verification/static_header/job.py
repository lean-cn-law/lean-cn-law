"""Single trusted, disposable POSIX CI workspace. No external snapshots."""
import os,sys,tempfile,subprocess as sp,json,hashlib,shutil,uuid,time
from pathlib import Path as P
from contextlib import contextmanager, nullcontext
def check(ok,msg):
    if not ok:raise RuntimeError(msg)
def h(f):
    with P(f).open('rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()
def fingerprint(o):return hashlib.sha256(json.dumps(o,sort_keys=True).encode()).hexdigest()
def command(*args,**kw):return sp.run(args,check=True,**kw)
def git(*args):return sp.check_output(['git','--no-optional-locks',*args])
root=P.cwd().resolve()
tools=P(__file__).parent.resolve()
def trusted_trial_context(env,approval="APPROVED_STATIC_HEADER_SHA"):
    check(approval in ("APPROVED_STATIC_HEADER_SHA","APPROVED_HISTORY_SHA","APPROVED_CORE_RESIDENT_SHA"),"unknown reviewed approval lane")
    # Re-use the existing protected-main resolver; a missing environment pin
    # is not an approval or a guessed first parent.
    sys.path.insert(0,str(root/'scripts'))
    import legacy_import_baseline as baseline
    check(env.get('GITHUB_ACTIONS')=='true' and env.get('GITHUB_EVENT_NAME')=='workflow_dispatch'
          and env.get(approval)==env.get('GITHUB_SHA')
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

def scan_source(path, candidates):
    # Only a prefilter for the existing Lean parser. Hash the entire file
    # even after a hit and carry split markers across bounded chunks.
    marker=b'formalized_article'
    digest=hashlib.sha256()
    suffix=b''
    found=False
    with path.open('rb') as stream:
        while block:=stream.read(65536):
            digest.update(block)
            if not found:
                found=marker in block or marker in suffix+block[:len(marker)-1]
                suffix=block[1-len(marker):]
    if found:
        candidates.append(path)
    return digest.hexdigest()

def headers_for(chosen, files):
    # Bind parser extents and group identity to the very same sealed bytes.
    headers={}
    for item in chosen:
        path=root/item['path']
        raw=path.read_bytes()
        check(hashlib.sha256(raw).hexdigest()==files[str(path)],'source drift after discovery')
        n=item['headerBytes']
        check(type(n) is int and 0<n<=len(raw),'invalid parser byte extent')
        # Native actual parser reports the end of the trimmed syntax. Only
        # whitespace may be excluded by this host; any comments or other
        # trailing bytes retain the original full exact-header grouping.
        reuse=item.get('reuseBytes',n)
        check(type(reuse) is int and 0<reuse<=n,'invalid parser reuse extent')
        if any(c not in b' \t\r\n' for c in raw[reuse:n]):reuse=n
        headers[str(path)]=dict(imports=item['imports'],headerBytes=n,rawSHA=hashlib.sha256(raw[:n]).hexdigest(),
                                reuseBytes=reuse,reuseSHA=hashlib.sha256(raw[:reuse]).hexdigest())
    return headers

def manifest(candidates=None):
    # Never seal generated/modified working sources as reviewed committed input.
    # Reports and temporary ignored artifacts are not inputs to this snapshot.
    inputs=['*.lean','lean-toolchain','lake-manifest.json','lakefile.toml','scripts/verification/static_header']
    check(sp.run(['git','diff','--quiet','HEAD','--',*inputs]).returncode==0,
          'tracked Lean/config/adapter source drift')
    check(not git('ls-files','--others','--exclude-standard','-z','--','*.lean'),
          'untracked Lean source in trial checkout')
    paths=[root/os.fsdecode(p) for p in git('ls-files','-z','--','*.lean','lean-toolchain','lake-manifest.json','lakefile.toml').split(b'\0') if p]
    check(all(f.is_file() and f.resolve()==f and '\n' not in str(f) and '\r' not in str(f) for f in paths),'non-canonical input')
    def seal_input(f):
        if candidates is not None and f.suffix=='.lean':
            return scan_source(f,candidates)
        return h(f)
    names=['compiler.py','job.py','controls.py','native_controls.py','resident_broker.py','resident_relay.c','source_seal.py','shared_qualification.py']
    check(all(h(tools/n)==h(root/'scripts/verification/static_header'/n) for n in names),'reviewed adapter source copy drift')
    return {str(f):seal_input(f) for f in [*paths,*(tools/n for n in names)]}
class _SharedSourceSeal:
    # Created only by shared_source_seal after the original protected CI
    # checks. No cross-job, disk-loaded or caller-supplied receipt is used.
    def __init__(self,context,files,approval):
        self.context=context;self.files=files;self.seal=fingerprint(files);self.approval=approval;self.active=True
        self.rosters=[]
    def verify_active(self,approval):
        check(self.active and approval==self.approval and
              trusted_trial_context(os.environ,approval=approval)==self.context,
              'shared source seal no longer matches protected job')
    def sources_for(self,paths):
        from source_seal import CONFIG, ADAPTERS
        for name in [*paths,*CONFIG,*ADAPTERS]:
            p=root/name
            check(p.resolve(strict=True)==p and p.is_file() and self.files.get(str(p))==h(p),
                  'requested source or common adapter changed')
        return dict(candidate=self.context['candidate'],requested=list(paths),sources=self.files)
    def register(self, receipt):
        self.rosters.append(receipt)

@contextmanager
def shared_source_seal(*,approval):
    """One actual full start/end seal per reviewed CI checkout.
    Keep each law receipt provisional until this context exits successfully;
    full stock/proof/history checks and original authoritative CI stay required.
    """
    ctx=trusted_trial_context(os.environ,approval=approval)
    started=time.monotonic();files=manifest()
    scope=_SharedSourceSeal(ctx,files,approval);scope.initial_seconds=time.monotonic()-started
    try:
        yield scope
    finally:
        scope.active=False
        started=time.monotonic()
        check(files==manifest() and scope.seal==fingerprint(files) and trusted_trial_context(os.environ,approval=approval)==ctx,
              'reviewed shared source changed before job completion')
        scope.final_seconds=time.monotonic()-started
    print('Reviewed shared source seal completed '+json.dumps(dict(candidate=ctx['candidate'],
          source=scope.seal,initial_seconds=scope.initial_seconds,final_seconds=scope.final_seconds,rosters=scope.rosters),sort_keys=True),flush=True)

def preparation_targets(resident):
    targets=['CnLawTools.HeaderCache.Detect','cnlaw-static-header']
    if resident:targets.append('cnlaw-static-resident')
    # The same independent registry controls are required in either frontend.
    return targets+['CnLaw.Kernel.Syntax.Source.EditionRegistry']

def discovered_compiler(private):
    # The reviewed real Lean detector and Shell --print-prefix use the
    # same getBuildDir. Independently require that its actual executable
    # is the corresponding installed compiler, then seal its actual bytes.
    receipt=json.loads((private/'compiler.json').read_bytes())
    check(isinstance(receipt,dict) and set(receipt)=={'prefix','executable'} and
          all(isinstance(v,str) and P(v).is_absolute() and not any(c in v for c in ('\n','\r','\x00'))
              for v in receipt.values()),'invalid detected compiler receipt')
    lean=(P(receipt['prefix'])/'bin/lean').resolve(strict=True)
    check(lean==P(receipt['executable']).resolve(strict=True) and lean.is_file() and
          os.access(lean,os.X_OK),'detector executable differs from installation')
    return dict(path=str(lean),sha=h(lean))

def checked_discovered_compiler(compiler):
    lean=P(compiler['path'])
    check(lean.resolve(strict=True)==lean and lean.is_file() and os.access(lean,os.X_OK) and
          h(lean)==compiler['sha'],'detected compiler changed before launch')
    return lean

def discover(possible,files,private,env,run_native):
    # The sole native eligibility detector. Callers choose a source roster,
    # never a law-specific acceleration list or a second parser.
    check(len(possible)==len(set(possible)),'duplicate requested source')
    (private/'files').write_text('\n'.join(possible)+'\n')
    detect=private/'DetectDriver.lean'
    detect.write_text('import CnLawTools.HeaderCache.Detect\nopen Lean Elab Command\nrun_cmd CnLawTools.HeaderCache.detect\n')
    run_native(['lake','env','lean','-j1','--root='+str(private),str(detect)],env)
    compiler=discovered_compiler(private)
    chosen=json.loads((private/'selected.json').read_bytes())
    check(all(item['path'] in possible for item in chosen),'unscanned target')
    check(len(chosen)==len(set(x['path'] for x in chosen)),'duplicate source')
    return chosen,headers_for(chosen,files),compiler

def grouped(chosen,headers,*,resident=False):
    sys.path.insert(0,str(tools))
    import compiler
    cohorts={}
    for x in chosen:
        header=headers[str(root/x['path'])]
        identity=compiler.header_reuse_key(header) if resident else [x['imports'],header['rawSHA']]
        cohorts.setdefault(fingerprint(identity),[]).append(x)
    return cohorts

def large_cohorts(cohorts):
    # Existing measured amortization rule. Keep each exact header group
    # together in the real Lake target queue, and compile all other requested
    # targets through ordinary Lean rather than silently removing them.
    return [x for cohort in cohorts.values() if len(cohort)>=12 for x in cohort]

def build_relay(source,output,expected):
    # A tiny C transport executable, never an alternate legal compiler. Its
    # exact source and current same-job host compiler/binary are sealed.
    check(h(source)==expected and not output.exists(),'unreviewed relay source/output')
    cc=shutil.which('cc');check(cc is not None,'host C compiler unavailable');cc=P(cc).resolve(strict=True)
    cc_sha=h(cc);version=sp.check_output([str(cc),'--version'])
    flags=['-std=c11','-O2','-Wall','-Wextra','-Werror']
    command(str(cc),*flags,str(source),'-o',str(output))
    check(output.is_file() and output.resolve()==output and os.access(output,os.X_OK) and h(source)==expected and h(cc)==cc_sha,'relay build/source/compiler drift')
    return dict(relay=str(output),relay_sha=h(output),relay_source_sha=expected,relay_cc_sha=cc_sha,relay_cc_version_sha=hashlib.sha256(version).hexdigest(),relay_flags=flags)

def resident_cpu_limit():
    sys.path.insert(0,str(tools))
    import resident_broker
    return resident_broker.cpu_capacity(maximum=3)

def launch(private,env,files,seal,chosen,headers,paths,mode,resident,run_native,compiler,workers=2,trim_header=False,shared=None,profile=False):
    # Same exact compiler adapter and same already-qualified private broker.
    # The actual Lake launcher owns all output, traces and build hashes.
    prepared_start=time.monotonic()
    if shared is None:check(files==manifest(),'source change before launch')
    else:
        check(mode=='--cold' and resident and files is shared.files,'invalid scoped launch')
        shared.verify_active(shared.approval)
        shared_policy=shared.sources_for(paths)
    sealed=time.monotonic()
    lean=checked_discovered_compiler(compiler)
    toolchain_ready=time.monotonic()
    policy=dict(lean=str(lean),lean_sha=compiler['sha'],root=str(root),job=fingerprint([seal,uuid.uuid4().hex]),ab=mode=="--ab",
                headers={str(root/x['path']):headers[str(root/x['path'])] for x in chosen},
                sources={str(root/x['path']):files[str(root/x['path'])] for x in chosen})
    if shared is not None:policy['sharedSourceSeal']=shared_policy
    check(not trim_header or resident,'trimmed header requires resident mode')
    if trim_header:policy['trimmedHeaderReuse']=True
    if profile:policy['profileQualification']=True
    shim=private/'compile';env=dict(env)
    if resident:
        binary=root/'.lake/build/bin/cnlaw-static-resident'
        check(binary.is_file() and binary.resolve()==binary and os.access(binary,os.X_OK),'missing native resident frontend')
        policy['resident']=dict(native=str(binary),sha=h(binary),workers=workers,**build_relay(tools/'resident_relay.c',shim,files[str(tools/'resident_relay.c')]))
        env['CNLAW_RESIDENT_LEAN']=str(lean)
    else:
        shutil.copyfile(tools/'compiler.py',shim);shim.chmod(0o700)
        check(h(shim)==files[str(tools/'compiler.py')],'compiler adapter changed')
    # Keep the complete job-seal map in the same-process broker only.
    # The trusted native Lake driver receives the candidate and requested
    # roots, never a reusable full-source authorization file.
    disk_policy=dict(policy)
    if shared is not None:
        disk_policy['sharedSourceSeal']={k:shared_policy[k] for k in ('candidate','requested')}
    (private/'policy.json').write_text(json.dumps(disk_policy))
    (private/'names').write_text('\n'.join(paths)+'\n')
    native=root/'.lake/build/bin/cnlaw-static-header'
    check(native.is_file() and native.resolve()==native and os.access(native,os.X_OK),'missing native header verification driver')
    start=time.monotonic()
    if resident:
        sys.path.insert(0,str(tools))
        import resident_broker
        server=resident_broker.serve(private,policy)
    else:server=nullcontext()
    with server as broker:
        run_native(['lake','env',str(native),str(shim),str(private/'names'),mode],env)
    result=dict(preparation_seconds=start-prepared_start,lake_seconds=time.monotonic()-start, preparation_detail_seconds=dict(source_reseal=sealed-prepared_start,toolchain_lookup=toolchain_ready-sealed,adapter=start-toolchain_ready))
    if resident:result.update(worker_telemetry=broker.measurements(),relay=policy["resident"])
    return result

def cold_order(possible,chosen):
    # Explicitly retain every originally requested source, including
    # unrecognized author syntax and small independent cohorts.
    accelerated=[x['path'] for x in chosen]
    check(len(accelerated)==len(set(accelerated)) and set(accelerated)<=set(possible),'invalid resident source partition')
    selected=set(accelerated)
    order=accelerated+[p for p in possible if p not in selected]
    check(len(order)==len(possible) and set(order)==set(possible),'incomplete cold roster')
    return order

def native_phase_profile(reports):
    # Bounded diagnostic summary of the already authenticated native receipt.
    # No extra compiler runs, no changed flags, no new eligibility decision.
    phases=("frontend","olean","ilean","c")
    for row in reports:
        ns=row["phaseNs"]
        check(len(ns)==len(phases) and all(type(x) is int and x>=0 for x in ns),
              "invalid actual native phase receipt")
    out={}
    for label,rows in (("ordinary_compared",[r for r in reports if len(r["records"])==2]),
                       ("resident_only",[r for r in reports if len(r["records"])==1])):
        summary={}
        for i,phase in enumerate(phases):
            ordered=sorted(rows,key=lambda r:(r["phaseNs"][i],r["module"]))
            if not ordered:
                summary[phase]={"sum_seconds":0,"median_seconds":None,"p95_seconds":None,"slowest":[]}
                continue
            size=len(ordered)
            summary[phase]={"sum_seconds":sum(r["phaseNs"][i] for r in ordered)/1e9,
                "median_seconds":ordered[(size-1)//2]["phaseNs"][i]/1e9,
                "p95_seconds":ordered[(95*size+99)//100-1]["phaseNs"][i]/1e9,
                "slowest":[{"module":r["module"],"seconds":r["phaseNs"][i]/1e9,
                            "artifact_bytes":{flag:a["bytes"] for flag,a in r["records"][-1]["artifacts"].items()}}
                           for r in reversed(ordered[-5:])]}
        out[label]={"count":len(rows),"phases":summary}
    return out

def cold_receipts(paths,chosen,files,reports):
    from lean_module_path import module_name_for_path
    eligible={module_name_for_path(P(x['path'])) for x in chosen}
    requested={module_name_for_path(P(path)):path for path in paths}
    names=[r['module'] for r in reports]
    check(len(names)==len(set(names)) and set(names)<=eligible,'invalid resident receipt roster')
    # Native --cold forbids prewarmed outputs and cache reuse. Every requested
    # module must now have a real Lake trace, regardless of resident fallback.
    traces={}
    for name,path in requested.items():
        stem=P(path).with_suffix('');trace=root/'.lake/build/lib/lean'/stem.with_suffix('.trace')
        check(trace.is_file() and trace.resolve()==trace and not trace.is_symlink(),"missing or linked actual Lake trace")
        entry=json.loads(trace.read_bytes())
        check(entry.get('synthetic') is False and entry.get('outputs',{}).get('o'),'missing actual compiler trace '+name)
        traces[name]=h(trace)
    ordinary=warm=0
    for r in reports:
        name=r['module'];source=root/requested[name];stem=P(requested[name]).with_suffix('')
        check(r['source']==files[str(source)] and h(source)==r['source'],'resident source drift')
        outputs={'-o':root/'.lake/build/lib/lean'/stem.with_suffix('.olean'),'-i':root/'.lake/build/lib/lean'/stem.with_suffix('.ilean'),'-c':root/'.lake/build/ir'/stem.with_suffix('.c')}
        setup=root/'.lake/build/ir'/stem.with_suffix('.setup.json')
        argv=r['argv']
        check(r['setup']['sha']==h(setup) and argv[argv.index('-o')-1]==str(source) and argv[argv.index('--setup')+1]==str(setup) and all(argv[argv.index(k)+1]==str(p) for k,p in outputs.items()),'resident actual call/setup drift')
        check(set(r['adapterSeconds'])=={'context','queue','beforeLoad','afterLoad','outputs','other'} and set(r['contextSeconds'])=={'resolve','region_prepare','other'} and len(r['phaseNs'])==4,'incomplete actual native phase receipt')
        labels=[x['label'] for x in r['records']]
        check(labels in (['resident'],['ordinary','resident']),'invalid actual resident phase')
        final=r['records'][-1]
        check(set(final['artifacts'])==set(outputs) and all(h(p)==final['artifacts'][k]['sha'] for k,p in outputs.items()),'resident Lake output drift')
        if labels==['ordinary','resident']:
            check(all(r['records'][0][k]==final[k] for k in ('artifacts','stdout','stderr')),'resident comparison drift');ordinary+=1
        else:warm+=1
    return dict(native_profile=native_phase_profile(reports),context_detail_seconds={k:sum(r["contextSeconds"][k] for r in reports) for k in ("resolve","region_prepare","other")},adapter_seconds={k:sum(r["adapterSeconds"][k] for r in reports) for k in ("context","queue","beforeLoad","afterLoad","outputs","other")},native_phase_seconds={k:sum(r["phaseNs"][i] for r in reports)/1e9 for i,k in enumerate(("frontend","olean","ilean","c"))},requested=len(paths),eligible=len(eligible),resident=len(names),ordinary_fallback=len(paths)-len(names),ordinary_comparisons=ordinary,warm_only=warm,trace_sha=fingerprint(traces),resident_receipts_sha=fingerprint(sorted(reports,key=lambda r:r['module'])),phase_seconds={phase:sum(op['seconds'] for r in reports for op in r['records'] if op['label']==phase) for phase in ('ordinary','resident')})

def cold_resident_build(paths,run_native,*,approval,workers=2,trim_header=False,shared=None,profile=False):
    """Reviewed exact cold roster, no prewarmed or externally supplied native artifacts.

    Caller prepares actual dependencies, verifies absent outputs, then retains
    its existing stock/proof/source/edition gates independently. This function
    neither chooses a law nor replaces any of the caller's obligations.
    """
    check(os.name=='posix' and sys.version_info>=(3,11),'POSIX CI required')
    check(not any(os.getenv(k) for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_OPTS','STATIC_JOB')),'start from clean shell')
    check((approval=="APPROVED_HISTORY_SHA" and os.getenv("CNLAW_HISTORY_RESIDENT")=="true") or (approval=="APPROVED_STATIC_HEADER_SHA" and os.getenv("CNLAW_DISPOSABLE_TRUSTED_JOB")=="1") or (approval=="APPROVED_CORE_RESIDENT_SHA" and os.getenv("CNLAW_CORE_RESIDENT_REQUEST")=="true"),"explicit reviewed resident mode required")
    check(not trim_header or (sys.platform=="linux" and (
          (approval=="APPROVED_HISTORY_SHA" and os.getenv("CNLAW_HISTORY_RESIDENT")=="true") or
          (approval=="APPROVED_CORE_RESIDENT_SHA" and os.getenv("CNLAW_CORE_RESIDENT_REQUEST")=="true"))),
          "trimmed header requires reviewed Linux resident history/Core mode")
    check(not profile or (approval=="APPROVED_HISTORY_SHA" and os.getenv("CNLAW_HISTORY_PROFILE")=="true"
          and trim_header and shared is None and len(paths)==12),"explicit separate reviewed profile required")
    ctx=trusted_trial_context(os.environ,approval=approval)
    check(paths and len(paths)==len(set(paths)),'empty or duplicate cold source roster')
    started=time.monotonic()
    if shared is None:files=manifest()
    else:
        check(isinstance(shared,_SharedSourceSeal),'unverified shared source seal')
        shared.verify_active(approval)
        shared.sources_for(paths)
        files=shared.files
    seal=fingerprint(files) if shared is None else shared.seal;initial_sealed=time.monotonic()
    from lean_module_path import module_name_for_path,source_path_for_module
    for p in paths:
        q=P(p);check(not q.is_absolute() and q.as_posix()==p and source_path_for_module(module_name_for_path(q)).as_posix()==p and str(root/q) in files,'unreviewed cold source')
    with tempfile.TemporaryDirectory(prefix='lean-local-') as temp:
        private=P(temp).resolve();env=dict(os.environ,STATIC_JOB=str(private));chosen,headers,compiler=discover(paths,files,private,env,run_native);recognized=len(chosen);chosen=large_cohorts(grouped(chosen,headers,resident=trim_header));order=cold_order(paths,chosen)
        detection_done=time.monotonic()
        launched=launch(private,env,files,seal,chosen,headers,order,'--cold',True,run_native,compiler,workers=workers,trim_header=trim_header,shared=shared,profile=profile)
        reports=[json.loads(q.read_bytes()) for q in private.glob('*.record.json')]
        receipt_started=time.monotonic()
        receipt=cold_receipts(paths,chosen,files,reports)
        receipts_ready=time.monotonic()
        if shared is None:
            check(files==manifest() and trusted_trial_context(os.environ,approval=approval)==ctx,'reviewed source changed during cold compile')
        else:
            shared.verify_active(approval)
            shared.sources_for(paths)
            check('sharedSourceClosure' in launched['worker_telemetry'],'missing actual shared closure receipt')
            shared.register(launched['worker_telemetry']['sharedSourceClosure'])
            receipt['sharedSourceSealStatus']='pending-whole-job-final-seal'
        receipt.update(dict(worker_telemetry=launched['worker_telemetry'],relay=launched['relay'],recognized=recognized,discovery_seconds=detection_done-started,
                            discovery_detail_seconds=dict(initial_seal=initial_sealed-started,detector_and_roster=detection_done-initial_sealed),
                            final_detail_seconds=dict(receipts=receipts_ready-receipt_started,source_reseal_and_context=time.monotonic()-receipts_ready),
                            launch_preparation_detail_seconds=launched['preparation_detail_seconds'],launch_preparation_seconds=launched['preparation_seconds'],lake_seconds=launched['lake_seconds'],total_seconds=time.monotonic()-started,commit=ctx['candidate'],source=seal,adopted=False,trimmed_header_reuse=trim_header))
        print('Cold resident actual author build '+json.dumps(receipt,sort_keys=True),flush=True)
        if profile:
            from verification.history_frontend_profile import profile_actual
            receipt['profile']=profile_actual(root,private,paths,files,reports,launched,compiler)
            if os.getenv("CNLAW_HISTORY_NATIVE_COMMAND_PROFILE","false")=="true":
                variants={v:profile_actual(root,private,paths,files,reports,launched,compiler,variant=v)
                          for v in ("ordinary-unprofiled","native-command-unprofiled","native-command-profile")}
                check(variants["ordinary-unprofiled"]["actual_worker_profile_sha"]==
                      variants["native-command-unprofiled"]["actual_worker_profile_sha"],
                      "native command changed unprofiled worker diagnostics")
                receipt['native_command_ab']=variants
                print("Actual native command resident A/B "+json.dumps(variants,sort_keys=True),flush=True)
        return receipt

def main():
    check(os.name=='posix' and sys.version_info>=(3,11),'POSIX CI, Python >=3.11')
    check(not any(os.getenv(k) for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_OPTS','STATIC_JOB')),'start from clean shell')
    t0=time.monotonic()
    candidates=[]
    files=manifest(candidates if len(sys.argv)>1 else None)
    seal=fingerprint(files)
    if len(sys.argv)==1:
        print(seal);return
    check(len(sys.argv)==3 and sys.argv[1] in ('--ab','--group','--resident-ab','--resident-group') and sys.argv[2]==seal,'trusted source digest required')
    check(os.getenv('CNLAW_DISPOSABLE_TRUSTED_JOB')=='1','use only a trusted disposable job')
    context=trusted_trial_context(os.environ)
    resident=sys.argv[1].startswith('--resident-')
    mode=sys.argv[1].replace('--resident-','--')
    print('Verified protected trial base',context['base'],'candidate',context['candidate'],flush=True)
    t1=time.monotonic()
    # Normal Lake preparation; no special flags on runtime, proof or legacy modules.
    command('lake','build',*preparation_targets(resident))
    command('lake','env',sys.executable,tools/'native_controls.py')
    with tempfile.TemporaryDirectory(prefix='lean-local-') as temp:
        job=P(temp).resolve()
        env=dict(os.environ,STATIC_JOB=str(job))
        t2=time.monotonic()
        sys.path.insert(0,str(root/'scripts'))
        from verification.verify import project_lean_modules
        from lean_module_path import source_path_for_module
        targets={source_path_for_module(m).as_posix() for m in project_lean_modules()}
        possible=[p.relative_to(root).as_posix() for p in candidates if p.relative_to(root).as_posix() in targets]
        run_native=lambda args,env:command(*args,env=env)
        chosen,headers,compiler=discover(possible,files,job,env,run_native)
        recognized=len(chosen)
        if not chosen:
            check(mode!='--ab','no actual eligible smoke inputs')
            print("no structurally eligible inputs; ordinary build only")
            if path:=os.getenv('CNLAW_HEADER_TRIAL_REPORT'):
                P(path).write_text(json.dumps(dict(mode=sys.argv[1],commit=context['candidate'],recognized=0,targets=0,ordinaryOnly=True,total=time.monotonic()-t0)))
            return
        cohorts=grouped(chosen,headers)
        if mode=='--ab':
            biggest=max(cohorts.values(),key=len)
            check(len(biggest)>=3,'need three actual same-header smoke candidates')
            chosen=sorted(biggest,key=lambda x:x['path'])[:3]
        else:
            # Conservative warm amortization threshold, based on measured pilot
            # costs and per-job setup/hash overhead. All smaller cohorts remain
            # ordinary formal compilation in the original verification.
            chosen=large_cohorts(cohorts)
            if not chosen:
                print("No large exact-header cohort; ordinary verification continues")
                if path:=os.getenv('CNLAW_HEADER_TRIAL_REPORT'):
                    P(path).write_text(json.dumps(dict(mode=sys.argv[1],commit=context['candidate'],recognized=recognized,targets=0,ordinaryOnly=True,total=time.monotonic()-t0)))
                return
        t3=time.monotonic()
        start=time.monotonic()
        launched=launch(job,env,files,seal,chosen,headers,[x['path'] for x in chosen],mode,resident,run_native,compiler)
        elapsed=launched["lake_seconds"]
        from lean_module_path import module_name_for_path
        recheckStart=time.monotonic()
        command('lake','--no-build','-q','query',*(f"+{module_name_for_path(P(x['path']))}:olean" for x in chosen))
        noBuildSeconds=time.monotonic()-recheckStart
        check(files==manifest(),'source drift during build')
        reports=[json.loads(q.read_bytes()) for q in job.glob('*.record.json')]
        for q in job.glob('*/ready.json'):
            cert=json.loads(q.read_bytes())
            check(all(h(f)==info['sha'] for f,info in cert['imports'].items()),'dependency changed')
        groups=len(set(r['key'] for r in reports))
        phases={phase:sum(op['seconds'] for r in reports for op in r['records'] if op['label']==phase) for phase in ('ordinary','save','load','resident')}
        end=time.monotonic()
        warmOnly=sum([op['label'] for op in r['records']]in (['load'],['resident']) for r in reports)
        # Accumulated process work, not wall time. Python startup, final
        # report IO and Lake scheduling remain in the workspace wall only.
        adapter={k:sum(r['adapterSeconds'][k] for r in reports)
                 for k in ('context','queue','beforeLoad','afterLoad','outputs','other')}
        summary=dict(adapter_seconds=adapter,mode=sys.argv[1],recognized=recognized,targets=len(chosen),intercepted=len(reports),groups=groups,warmOnly=warmOnly,
            unmeasured=len(chosen)-len(reports),child_seconds=phases,wall_seconds=dict(input=t1-t0,
            dependencies=t2-t1,recognition=t3-t2,seal=start-t3+launched["preparation_seconds"],workspace=elapsed,
            recheck=end-recheckStart,noBuildSeconds=noBuildSeconds,total=end-t0),source=seal,
            commit=context['candidate'],stockLakeNoBuild=True)
        if resident:summary.update(worker_telemetry=launched["worker_telemetry"],relay=launched["relay"],context_detail_seconds={k:sum(r["contextSeconds"][k] for r in reports) for k in ("resolve","region_prepare","other")})
        print(json.dumps(dict(summary,measured=reports)))
        if mode=='--ab':
            check(len(reports)==len(chosen) and groups==1,'need all three real same-setup compiler calls; ordinary Lake hits are not measurements')
        if mode=='--group':
            # A cache hit/fallback is still valid ordinary Lake; never call it
            # an accelerated intercept. Report each independently proved cohort.
            for q in job.glob('*/ready.json'):
                cert=json.loads(q.read_bytes())
                check(len(set(cert['testedNames']))==len(cert['testedNames']),'duplicate proof name')
        if path:=os.getenv('CNLAW_HEADER_TRIAL_REPORT'):
            P(path).write_text(json.dumps(summary,sort_keys=True))
    # Original verification continues independently in CI.
if __name__=='__main__':main()
