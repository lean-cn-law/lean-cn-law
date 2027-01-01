"""Exact official advisory smoke. No legal author artifact or required gate touched.
Uses the real pinned Lake native driver, private actual broker, original Lean
compiler outputs and a false-proof negative. All outputs stay in this job.
"""
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys,tempfile,time
import compiler,job,resident_broker

ROOT=Path(__file__).resolve().parents[3]

def require(ok,msg):
    if not ok:raise RuntimeError(msg)

def git(*args):return subprocess.check_output(['git','--no-optional-locks',*args],cwd=ROOT)

def checked_source(commit,name):
    tracked=git('show',f'{commit}:{name}');actual=(ROOT/name).read_bytes();require(actual==tracked,f'reviewed source changed: {name}');return actual

def verify_source(ctx):
    require(git('rev-parse','HEAD').decode().strip()==ctx['candidate'] and not git('status','--porcelain','--untracked-files=no').strip(),'reviewed checkout changed')


def main():
    require(Path.cwd().resolve()==ROOT,'wrong reviewed root')
    require(os.getenv('CNLAW_DISPOSABLE_TRUSTED_JOB')=='1','not reviewed disposable job')
    require(not os.getenv('HISTORY_REQUEST') and not os.getenv('SEMANTIC_REQUEST'),'smoke is a distinct advisory selection')
    ctx=job.trusted_trial_context(os.environ);verify_source(ctx);commit=ctx['candidate']
    copied=['lean-toolchain','CnLawTools/HeaderCache/LakeNative.lean','CnLawTools/HeaderCache/ResidentFrontend.lean','CnLawTools/HeaderCache/ResidentFrontendCore.lean','scripts/lean_module_path.py','scripts/verification/static_header/compiler.py','scripts/verification/static_header/resident_broker.py','scripts/verification/static_header/resident_relay.c','scripts/verification/static_header/job.py','scripts/verification/static_header/resident_smoke.py']
    source={name:checked_source(commit,name) for name in copied};source_sha={name:hashlib.sha256(value).hexdigest() for name,value in source.items()}
    lean_prefix=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip()).resolve(strict=True);lean=lean_prefix/'bin/lean';lake=lean_prefix/'bin/lake'
    expected=source['lean-toolchain'].decode().strip().split(':')[-1].removeprefix('v');version=subprocess.check_output([lean,'--version'],text=True);require(f'version {expected},' in version,'actual compiler differs from reviewed toolchain pin')
    with tempfile.TemporaryDirectory(prefix='cnlaw-rs-') as tmp:
        base=Path(tmp).resolve();fixture=base/'work';fixture.mkdir();(fixture/'Trial').mkdir();(fixture/'scripts').mkdir();(fixture/'lean-toolchain').write_bytes(source['lean-toolchain']);(fixture/'LakeNative.lean').write_bytes(source['CnLawTools/HeaderCache/LakeNative.lean']);(fixture/'ResidentFrontend.lean').write_bytes(source['CnLawTools/HeaderCache/ResidentFrontend.lean']);(fixture/'CnLawTools/HeaderCache').mkdir(parents=True);(fixture/'CnLawTools/HeaderCache/ResidentFrontendCore.lean').write_bytes(source['CnLawTools/HeaderCache/ResidentFrontendCore.lean']);(fixture/'scripts/lean_module_path.py').write_bytes(source['scripts/lean_module_path.py'])
        (fixture/'lakefile.toml').write_text('''name = "residentStockSmoke"
[[lean_lib]]
name = "Trial"
[[lean_lib]]
name = "CnLawTools"
roots = ["CnLawTools.HeaderCache.ResidentFrontendCore"]
[[lean_exe]]
name = "native-lake"
root = "LakeNative"
supportInterpreter = true
[[lean_exe]]
name = "resident-pilot"
root = "ResidentFrontend"
supportInterpreter = true
''')
        # No law name or author-specific parser. Use actual Lean declarations,
        # distinct namespaces, private names, a numbered module path and proof.
        prefix='import Lean.Elab.Frontend\n'
        names=['A','12-Marked','C'];values=[3,4,5];modules=['Trial.A','Trial.«12-Marked»','Trial.C']
        # Real independent source files sharing the same trimmed syntax,
        # with different raw trailing whitespace. All three are still
        # independently ordinarily compiled and compared in the --ab lane.
        actual_headers={stem:prefix+suffix for stem,suffix in zip(names,['','\n',' \t\n'])}
        for stem,value,n in zip(names,values,['A','Marked','C']):
            (fixture/f'Trial/{stem}.lean').write_text(actual_headers[stem]+f'namespace Trial{n}\ndef a : Nat := {value}\nprivate def b := a + 2\ntheorem good : b = {value+2} := rfl\nend Trial{n}\n')
        (fixture/'Trial/Bad.lean').write_text(prefix+'namespace TrialBad\ndef a : Nat := 5\nprivate def b := a + 2\ntheorem bad : b = 8 := rfl\nend TrialBad\n')
        env={**os.environ,'LEAN_NUM_THREADS':'2'}
        # Do not carry the real legal workspace's search paths or snapshot
        # configuration into this tiny independent fixture.
        for name in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_OPTS','STATIC_JOB'):env.pop(name,None)
        def run(*args,check=True,capture=False,extra=None):
            return subprocess.run([str(x) for x in args],cwd=fixture,env={**env,**(extra or {})},check=check,capture_output=capture)
        t=time.monotonic();run(lake,'--no-cache','build','native-lake','resident-pilot',*(f'+{m}:olean' for m in modules));stock_seconds=time.monotonic()-t
        def artifacts(stem):return {'-o':fixture/f'.lake/build/lib/lean/Trial/{stem}.olean','-i':fixture/f'.lake/build/lib/lean/Trial/{stem}.ilean','-c':fixture/f'.lake/build/ir/Trial/{stem}.c'}
        def setup(stem):return fixture/f'.lake/build/ir/Trial/{stem}.setup.json'
        original={str(p):compiler.h(p) for stem in names for p in artifacts(stem).values()};paths=[fixture/f'Trial/{n}.lean' for n in names]
        native=fixture/'.lake/build/bin/resident-pilot';loader=fixture/'.lake/build/bin/native-lake';private=base/'job';private.mkdir(mode=0o700);relay_source=base/'resident_relay.c';relay_source.write_bytes(source['scripts/verification/static_header/resident_relay.c']);shim=private/'compile';relay=job.build_relay(relay_source,shim,source_sha['scripts/verification/static_header/resident_relay.c'])
        trimmed=prefix.rstrip().encode()
        headers={str(f):dict(imports=['Lean.Elab.Frontend'],headerBytes=len(actual_headers[f.stem].encode()),
                    rawSHA=hashlib.sha256(actual_headers[f.stem].encode()).hexdigest(),
                    reuseBytes=len(trimmed),reuseSHA=hashlib.sha256(trimmed).hexdigest()) for f in paths}
        policy=dict(lean=str(lean),lean_sha=compiler.h(lean),root=str(fixture),job=job.fingerprint([commit,source_sha]),ab=True,trimmedHeaderReuse=True,headers=headers,sources={str(f):compiler.h(f) for f in paths},resident=dict(native=str(native),sha=compiler.h(native),workers=1,**relay));(private/'policy.json').write_text(json.dumps(policy));(private/'names').write_text('\n'.join(f.relative_to(fixture).as_posix() for f in paths)+'\n')
        # Actual Lake independently rejects even a well-formed but wrong
        # compiler receipt before clearing any ordinary output or using a shim.
        (private/'policy.json').write_text(json.dumps(dict(policy,lean=str(native))))
        wrong=run(lake,'env',loader,shim,private/'names','--ab',check=False,capture=True,
            extra={'STATIC_JOB':str(private),'CNLAW_RESIDENT_LEAN':str(lean)})
        require(wrong.returncode!=0 and b'detected compiler differs from Lake installation' in wrong.stdout+wrong.stderr and
                all(compiler.h(f)==h for f,h in original.items()),'wrong compiler policy was not rejected before mutation')
        (private/'policy.json').write_text(json.dumps(policy))
        t=time.monotonic()
        with resident_broker.serve(private,policy) as broker:run(lake,'env',loader,shim,private/'names','--ab',extra={'STATIC_JOB':str(private),'CNLAW_RESIDENT_LEAN':str(lean)})
        broker_seconds=time.monotonic()-t;run(lake,'--no-build','--no-cache','-q','query',*(f'+{m}:olean' for m in modules))
        reports=[json.loads(p.read_bytes()) for p in sorted(private.glob('*.record.json'))];require(len(reports)==3 and all([x['label'] for x in r['records']]==['ordinary','resident'] and compiler.same(*r['records']) for r in reports),'actual Lake did not run all three resident comparisons');require({r['module'] for r in reports}==set(modules),'wrong real Lake modules');require(all(compiler.h(f)==v for f,v in original.items()),'resident outputs differ from independently built original Lake artifacts')
        # Qualify the same generic --cold mode used by the whole history
        # roster, including a genuine ordinary compiler fallback. None of
        # these three independently authored fixture modules has been built.
        cold_names=['ColdA','ColdB','ColdLegacy'];cold_modules=['Trial.'+n for n in cold_names]
        for stem,value in zip(cold_names,[6,7,8]):
            text=prefix+f'namespace {stem}\ndef a : Nat := {value}\nprivate def b := a + 2\ntheorem good : b = {value+2} := rfl\nend {stem}\n'
            (fixture/f'Trial/{stem}.lean').write_text(text)
            require(all(not p.exists() for p in artifacts(stem).values()) and not setup(stem).exists(),'cold fixture was prewarmed')
        cold_paths=[fixture/f'Trial/{n}.lean' for n in cold_names];cold_job=base/'cold';cold_job.mkdir(mode=0o700)
        cold_shim=cold_job/'compile';cold_relay=job.build_relay(relay_source,cold_shim,source_sha['scripts/verification/static_header/resident_relay.c']);cold_policy=dict(policy,job=job.fingerprint([commit,source_sha,'cold']),ab=False,resident=dict(native=str(native),sha=compiler.h(native),workers=1,**cold_relay),
            headers={str(f):dict(imports=['Lean.Elab.Frontend'],headerBytes=len(prefix.encode()),rawSHA=hashlib.sha256(prefix.encode()).hexdigest()) for f in cold_paths[:2]},
            sources={str(f):compiler.h(f) for f in cold_paths[:2]})
        (cold_job/'policy.json').write_text(json.dumps(cold_policy));(cold_job/'names').write_text('\n'.join(f.relative_to(fixture).as_posix() for f in cold_paths)+'\n')
        with resident_broker.serve(cold_job,cold_policy) as cold_broker:run(lake,'env',loader,cold_shim,cold_job/'names','--cold',extra={'STATIC_JOB':str(cold_job),'CNLAW_RESIDENT_LEAN':str(lean)})
        run(lake,'--no-build','--no-cache','-q','query',*(f'+{m}:olean' for m in cold_modules))
        cold_reports=[json.loads(p.read_bytes()) for p in cold_job.glob('*.record.json')];require({r['module'] for r in cold_reports}==set(cold_modules[:2]) and all([x['label'] for x in r['records']]==['ordinary','resident'] and compiler.same(*r['records']) for r in cold_reports),'cold resident/fallback roster mismatch')
        cold_stock={str(p):compiler.h(p) for stem in cold_names for p in artifacts(stem).values()};cold_traces={stem:compiler.h(fixture/f'.lake/build/lib/lean/Trial/{stem}.trace') for stem in cold_names}
        # The unknown-to-resident fixture was genuinely built by ordinary
        # Lean. Independently compare all three cold outputs to stock compiler.
        cold_compare=base/'cold-ordinary';cold_compare.mkdir();cold_env={**env,'LEAN_PATH':str(fixture/'.lake/build/lib/lean'),'LEAN_NUM_THREADS':'1'}
        for stem in cold_names:
            a=cold_compare/stem;a.mkdir();ap={k:a/p.name for k,p in artifacts(stem).items()};src=fixture/f'Trial/{stem}.lean';p=subprocess.run([str(lean),str(src),*(x for k,v in ap.items() for x in (k,str(v))),'--setup',str(setup(stem)),'--json'],cwd=fixture,env=cold_env,capture_output=True);require(p.returncode==0 and not p.stdout and not p.stderr and all(compiler.h(ap[k])==cold_stock[str(f)] for k,f in artifacts(stem).items()),'cold independent ordinary byte comparison failed')
        # Reusing --cold on a genuinely prewarmed source must fail without
        # deleting, copying or rewriting its outputs or actual Lake trace.
        rejected=run(lake,'env',loader,cold_shim,cold_job/'names','--cold',check=False,capture=True,extra={'STATIC_JOB':str(cold_job),'CNLAW_RESIDENT_LEAN':str(lean)})
        require(rejected.returncode!=0 and b'cold target already built' in rejected.stdout+rejected.stderr and all(compiler.h(p)==h for p,h in cold_stock.items()) and all(compiler.h(fixture/f'.lake/build/lib/lean/Trial/{n}.trace')==h for n,h in cold_traces.items()),'prewarmed --cold target not refused without mutation')
        # The stock Lake negative creates its actual setup but must not emit
        # any of the three compiler outputs. It is not installed as a proof.
        bad=run(lake,'--no-cache','-v','build','+Trial.Bad:olean',check=False,capture=True)
        require(bad.returncode!=0 and b'Type mismatch' in bad.stdout+bad.stderr and all(not p.exists() for p in artifacts('Bad').values()),'ordinary failed-proof control did not fail')
        # Test the production streaming native worker on A -> bad -> C with
        # that actual setup and actual compiler command shape. Outputs are
        # private, never placed in Lake's authoritative output directories.
        lean_path=str(fixture/'.lake/build/lib/lean');testenv={**env,'LEAN_PATH':lean_path,'LEAN_NUM_THREADS':'1'};negative=base/'negative';negative.mkdir();manifest=[];ordinary={}
        for stem in ['A','Bad','C']:
            a=negative/'ordinary'/stem;b=negative/'resident'/stem;a.mkdir(parents=True);b.mkdir(parents=True);src=fixture/f'Trial/{stem}.lean';ap={k:a/p.name for k,p in artifacts(stem).items()};bp={k:b/p.name for k,p in artifacts(stem).items()};args=[str(lean),str(src),*(x for k,p in ap.items() for x in (k,str(p))),'--setup',str(setup(stem)),'--json'];p=subprocess.run(args,cwd=fixture,env=testenv,capture_output=True);require((p.returncode!=0)==(stem=='Bad'),'ordinary direct negative status mismatch');(a/'stdout').write_bytes(p.stdout);(a/'stderr').write_bytes(p.stderr);require(stem!='Bad' or (b'Type mismatch' in p.stdout+p.stderr and all(not x.exists() for x in ap.values())),'ordinary direct wrong proof diagnostic/artifacts');ordinary[stem]={q.name:compiler.h(q) for q in a.iterdir()};manifest.append(dict(source=str(src),setup=str(setup(stem)),olean=str(bp['-o']),ilean=str(bp['-i']),c=str(bp['-c']),stdout=str(b/'stdout'),stderr=str(b/'stderr'),options=[]))
        proc=subprocess.run([str(native),str(lean_prefix),'--stream'],input=b''.join(json.dumps(x).encode()+b'\n' for x in manifest),cwd=fixture,env=testenv,capture_output=True);phase=[json.loads(line) for line in proc.stdout.splitlines()];require(proc.returncode==1 and [v['ok'] for v in phase]==[True,False,True],'resident did not reject false proof and preserve next independent legal state');require(all(ordinary[stem]=={q.name:compiler.h(q) for q in (negative/'resident'/stem).iterdir()} for stem in ordinary),'stream negative diagnostic or artifact mismatch')
        # The real Lake metadata was created by its own elabArts jobs; no
        # trace/cache file is copied from our direct comparison directories.
        traces={stem:compiler.h(fixture/f'.lake/build/lib/lean/Trial/{stem}.trace') for stem in names};verify_source(ctx);require(all(checked_source(commit,n)==v for n,v in source.items()) and job.trusted_trial_context(os.environ)==ctx,'reviewed provenance changed')
        print('RESIDENT_STOCK_SMOKE '+json.dumps(dict(candidate=commit,protectedBase=ctx['base'],native=policy['resident']['sha'],relay=relay,workerTelemetry=broker.measurements(),sourceSHA=source_sha,stockBuildSeconds=stock_seconds,brokerWallSeconds=broker_seconds,actualLakeStock=True,ordinaryArtifacts=original,stockTraces=traces,records=reports,cold=dict(actualLakeStock=True,requested=3,resident=2,ordinaryFallback=1,relay=cold_relay,workerTelemetry=cold_broker.measurements(),artifacts=cold_stock,traceSHA=cold_traces,prewarmedRejected=True),streamNegative=dict(rc=proc.returncode,phase=phase,byteIdentical=True),adopted=False),sort_keys=True),flush=True)

if __name__=='__main__':main()
