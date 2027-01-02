"""Reviewed actual two-law shared source-seal qualification; no default CI change.

Run only in the same protected official workflow_dispatch checkout with
APPROVED_HISTORY_SHA=GITHUB_SHA and CNLAW_HISTORY_RESIDENT=true.
The two selected real-law rosters are qualification inputs, not infrastructure
hardcoding or a replacement for complete CI.
"""
import hashlib,json,os,sys,time,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'scripts'))
from verification.history_qualification import require_reviewed_source, require_unbuilt, actual_author_outputs
from verification.partition_trial import build, package_targets, project_rows, digest, run, resolve_packages
from verification.check_architecture_imports import formalized_modules
from verification.embedded_article_tests import discover_embedded_articles
from verification.run_registered_audits import Audit,run_audits
from verification.static_header import job as frontend
from check_term_import_cycles import header_imports
from lean_module_path import source_path_for_module

def require(ok,message):
    if not ok:raise ValueError(message)

def rosters():
    modules=set(formalized_modules(ROOT))
    preamble=sorted(m for m in modules if m.startswith('CnLaw.Semantics.Constitution.«0-Preamble».'))
    civil=[
        'CnLaw.Semantics.CivilCommercial.CivilCode.«3-Contracts».«965-Brokerage»',
        'CnLaw.Semantics.CivilCommercial.CivilCode.«6-Succession».«1124-LegacyAcceptance»']
    require(len(preamble)==13 and set(civil)<=modules,'actual authorized pilot roster changed')
    return [preamble,civil]

def main():
    require(len(sys.argv)==1 and os.getenv('CNLAW_HISTORY_RESIDENT')=='true' and os.getenv('CNLAW_HISTORY_SHARED_SEAL')=='true','explicit reviewed shared history qualification required')
    approval='APPROVED_HISTORY_SHA';sha=os.environ[approval]
    require_reviewed_source(sha,root=ROOT)
    frontend.trusted_trial_context(os.environ,approval=approval)
    require(ROOT.resolve()==frontend.root,'wrong reviewed checkout')
    resolve_packages()
    subprocess.run([sys.executable,"scripts/verification/generate_constitution_historical_corpus.py"],cwd=ROOT,check=True)
    require_reviewed_source(sha,root=ROOT)
    groups=rosters();all_modules=[m for group in groups for m in group]
    paths=[source_path_for_module(m).as_posix() for m in all_modules]
    tracked=set(subprocess.check_output(['git','ls-files','-z','--','*.lean'],cwd=ROOT,text=True).split('\0'))
    require(len(paths)==len(set(paths)) and all(p in tracked for p in paths),'untracked or duplicate original author')
    require_unbuilt(all_modules,root=ROOT)
    started=time.monotonic()
    imports=set().union(*header_imports(ROOT,paths))-set(all_modules)
    local={m for m in imports if source_path_for_module(m).as_posix() in tracked}
    deps=sorted(local|set(package_targets({"external":sorted(imports-local)})))
    build(deps,label='shared-qualification-author-dependencies',maximum_threads=2)
    build(deps,stock=True,label='shared-qualification-author-dependencies')
    run(['lake','--no-cache','build',*frontend.preparation_targets(True)],label='shared-qualification-tools',threads=2)
    run(['lake','env',sys.executable,str(frontend.tools/'native_controls.py')],label='shared-qualification-original-controls',threads=1)
    require_unbuilt(all_modules,root=ROOT)
    prepared=time.monotonic();workers=frontend.resident_cpu_limit()
    def execute(args,env):
        transport=['STATIC_JOB='+env['STATIC_JOB']]
        if 'CNLAW_RESIDENT_LEAN' in env:transport.append('CNLAW_RESIDENT_LEAN='+env['CNLAW_RESIDENT_LEAN'])
        run(['env',*transport,*args],label='shared-qualification-resident-actual',threads=workers)
    results=[]
    with frontend.shared_source_seal(approval=approval) as scope:
        for index,group in enumerate(groups):
            author_paths=[source_path_for_module(m).as_posix() for m in group]
            begin=time.monotonic()
            require_unbuilt(group,root=ROOT)
            q=frontend.cold_resident_build(author_paths,execute,approval=approval,workers=workers,trim_header=True,shared=scope)
            cold=time.monotonic()
            require(q['requested']==len(group) and q['resident']+q['ordinary_fallback']==len(group),'incomplete actual source roster')
            require(q['sharedSourceSealStatus']=='pending-whole-job-final-seal','not actual shared source scope')
            s=q['worker_telemetry']['sharedSourceClosure']
            require(s['candidate']==sha and s['requested']==len(group),'wrong actual source closure')
            if index==0:
                require(q['resident']>0 and q['ordinary_comparisons']>0,
                        'qualification did not exercise real native + ordinary comparison')
            else:
                # Existing minimum cohort policy applies unchanged: two
                # CivilCode sources take actual ordinary fallback.
                require(q['resident']==0 and q['ordinary_fallback']==len(group),'unexpected small-cohort behavior')
            build(group,stock=True,label='shared-qualification-stock-law')
            actual=actual_author_outputs(group,root=ROOT)
            artifacts=project_rows(group)
            artifact_sha=hashlib.sha256(json.dumps({k:digest(v) for k,v in artifacts.items()},sort_keys=True).encode()).hexdigest()
            results.append(dict(roster=group,author_seconds=cold-begin,
                stock_inventory_seconds=time.monotonic()-cold,artifacts=len(artifacts),artifact_sha=artifact_sha,
                actual_traces=len(actual["traces"]),actual_diagnostics=len(actual["diagnostics"]),receipt=q))
    sealed=time.monotonic()
    # Only after whole-job final source seal may these receipts count as verified.
    require_reviewed_source(sha,root=ROOT)
    available=set(discover_embedded_articles(ROOT))
    audits=[Audit(ROOT/p,embedded=True) for p in paths]
    require(all(a.file in available for a in audits),'actual author embedded test missing')
    run_audits(audits,root=ROOT)
    require_reviewed_source(sha,root=ROOT)
    print('Actual shared source-seal two-law qualification '+json.dumps(dict(candidate=sha,
        whole_job_final_seal=True,dependency_and_tools_seconds=prepared-started,
        shared_initial_seal_seconds=scope.initial_seconds,shared_final_seal_seconds=scope.final_seconds,
        law_compile_and_shared_seal_seconds=sealed-prepared,
        actual_embedded_proof_seconds=time.monotonic()-sealed,law_results=results,
        complete_online_ci_still_required=True),sort_keys=True),flush=True)
if __name__=='__main__':main()
