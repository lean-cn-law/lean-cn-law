"""Protected, diagnostic-only profiling of one real retained author cohort.

The actual unprofiled cold resident invocation retains its ordinary compiler
comparisons and stock checks. No profiled artifact becomes a proof input.
"""
from pathlib import Path
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import time

from lean_module_path import source_path_for_module
from verification.constitution_history_audit import history_modules
from verification.history_qualification import require_reviewed_source
from verification.embedded_article_tests import discover_embedded_articles
from verification.partition_trial import resolve_packages
from verification.run_registered_audits import Audit, run_audits
from verification.static_header import job as frontend
from verification.ci_build_resources import run_command

ROOT=Path(__file__).resolve().parents[2]
PROFILE_OPTIONS=("profiler=true","profiler.threshold=1000000")
# Real previous full156 receipt: difficult warm articles plus actual
# historical, interpretation, and compact controls. This is a diagnostic
# sample, not a law-specific compiler feature or proof coverage claim.
SAMPLE=(
    "067-StandingCommitteePowers","001-StateNature","089-StateCouncilPowers",
    "062-CongressPowers","011-NonPublicEconomy","005-NewDemocraticRevolution",
    "012-InternationalRelations","007-FundamentalTasks","079-PresidentialElection",
    "014-EconomicDevelopment","141-NationalFlagAndAnthem","143-Capital",
)


def require(flag,message):
    if not flag:raise ValueError(message)


def sample_modules(root):
    actual=history_modules(root)
    by_stem={}
    for module in actual:
        stem=source_path_for_module(module).stem
        require(stem not in by_stem,"ambiguous actual profile author")
        by_stem[stem]=module
    require(len(SAMPLE)==len(set(SAMPLE))==12 and set(SAMPLE)<=by_stem.keys(),
            "reviewed real profile sample changed")
    return [by_stem[s] for s in SAMPLE]


def parse_exclusive_profile(raw):
    # Pinned Lean4.36 src/library/time_task.cpp emits cumulative exclusive
    # categories in its final stderr block; timeit.cpp uses ms or s.
    lines=raw.decode("utf-8","strict").splitlines()
    marker="cumulative profiling times:"
    require(lines.count(marker)==1,"missing/duplicate actual Lean cumulative profile")
    categories={}
    for line in lines[lines.index(marker)+1:]:
        m=re.fullmatch(r"\t(.+?) ([0-9]+(?:\.[0-9]+)?(?:[eE][-+]?\d+)?)(m?)s",line)
        require(m is not None,"invalid actual Lean profile row")
        name=m.group(1).strip();value=float(m.group(2))* (0.001 if m.group(3) else 1.0)
        require(name not in categories and name and math.isfinite(value) and value>=0,
                "invalid actual exclusive profile category")
        categories[name]=value
    require({"parsing","elaboration"}<=categories.keys(),"missing actual parse/elaboration profile")
    return categories


def profile_options(argv):
    end=argv.index("-o")-1
    flags=argv[:end]
    require(all(v.startswith("-D") and "=" in v[2:] for v in flags),
            "unsupported actual profile compiler flags")
    opts=[v[2:] for v in flags]
    require(not any(v.split("=",1)[0] in ("profiler","profiler.threshold") for v in opts),
            "actual baseline already profiled")
    return [*opts,*PROFILE_OPTIONS]


def checked_driver(root):
    rel=Path(__file__).resolve().relative_to(root).as_posix()
    committed=subprocess.check_output(["git","show","HEAD:"+rel],cwd=root)
    require(hashlib.sha256(committed).hexdigest()==frontend.h(root/rel),
            "reviewed profile driver changed")


def profile_actual(root, private, paths, files, reports, launched, detected, *, variant="exclusive-profile"):
    """Exact actual compiler calls from the just-completed unprofiled cohort."""
    from verification.static_header import compiler
    sys.path.insert(0,str(frontend.tools))
    import resident_broker
    profile_start=time.monotonic()
    sha=os.environ["APPROVED_HISTORY_SHA"]
    require_reviewed_source(sha,root=root)
    checked_driver(root)
    require(len(paths)==len(reports)==12 and len({r["key"] for r in reports})==1,
            "profile requires one actual supported resident cohort")
    actual={r["module"]:r for r in reports}
    from lean_module_path import module_name_for_path
    names=[module_name_for_path(Path(path)) for path in paths]
    require(len(actual)==12 and set(names)==actual.keys(),"profile actual roster mismatch")
    lean=frontend.checked_discovered_compiler(detected)
    native=Path(launched["relay"]["native"])
    require(native.resolve(strict=True)==native and frontend.h(native)==launched["relay"]["sha"],
            "profile native frontend identity drift")
    require(variant in ("exclusive-profile","ordinary-unprofiled","native-command-unprofiled","native-command-profile"),
            "unknown reviewed profile variant")
    native_command=variant.startswith("native-command")
    profiling=variant in ("exclusive-profile","native-command-profile")
    if variant!="exclusive-profile":
        require(os.getenv("CNLAW_HISTORY_NATIVE_COMMAND_PROFILE")=="true" and
                os.getenv("CNLAW_HISTORY_PROFILE")=="true","explicit native command profile required")
    if native_command:
        native=root/".lake/build/bin/cnlaw-static-resident-native-command"
        require(native.resolve(strict=True)==native and native.is_file() and not native.is_symlink(),
                "noncanonical native command binary")
        symbols=subprocess.check_output(["nm","-g",str(native)],cwd=root)
        require(b"CnLaw_Kernel_Syntax_Compiler_Command_0__CnLaw_Syntax_elabFormalizedArticle" in symbols
                and b"CnLaw_Syntax_Static_Lower_articleExpr" in symbols,
                "native command binary lacks actual compiler symbols")
    native_receipt=compiler.bind(native);lean_receipt=compiler.bind(lean)
    ledger=resident_broker.RegionLedger([root/".lake/build",root/".lake/packages",lean.parent.parent/"lib"])
    base=private/variant;base.mkdir()
    reqs=[];checks=[];lean_paths=set()
    for name,path in zip(names,paths,strict=True):
        row=actual[name];argv=row["argv"];source=root/path
        stem=Path(path).with_suffix("")
        setup=root/".lake/build/ir"/stem.with_suffix(".setup.json")
        require(argv[argv.index("-o")-1]==str(source) and argv[argv.index("--setup")+1]==str(setup)
                and source.resolve(strict=True)==source and frontend.h(source)==row["source"]==files[str(source)]
                and compiler.bind(setup)==row["setup"],"profile actual source/setup drift")
        descriptor=json.loads(setup.read_bytes())
        require(not descriptor.get("isModule") and not descriptor.get("plugins") and not descriptor.get("imports"),
                "profile unsupported actual setup")
        plan=ledger.prepare(dict(importArts=descriptor["importArts"],dynlibs=descriptor["dynlibs"]))
        ledger.authenticate(plan)
        lean_paths.add(row["profileLeanPath"])
        result=row["records"][-1]
        require(result["label"]=="resident","profile input is not native")
        work=base/compiler.sig(name);work.mkdir()
        request=dict(source=str(source),setup=str(setup),olean=str(work/"article.olean"),
                     ilean=str(work/"article.ilean"),c=str(work/"article.c"),
                     stdout=str(work/"stdout"),stderr=str(work/"stderr"),options=profile_options(argv) if profiling else profile_options(argv)[:-len(PROFILE_OPTIONS)])
        reqs.append(request);checks.append((row,result,setup,source,plan,request))
    require(len(lean_paths)==1 and all(isinstance(p,str) and p and "\0" not in p for p in lean_paths),
            "profile actual Lean search path mismatch")
    require(len({tuple(r["options"]) for r in reqs})==1,"profile actual flag cohort differs")
    manifest=base/"requests.json";manifest.write_text(json.dumps(reqs))
    out=base/"worker.stdout";err=base/"worker.stderr"
    require(resident_broker.available_bytes()>=2*resident_broker.FLOOR,"profile resident admission")
    started=time.monotonic()
    argv=["bash","-c",'out=$1; err=$2; shift 2; exec "$@" >"$out" 2>"$err"',
          "reviewed-profile",str(out),str(err),"env","LEAN_PATH="+next(iter(lean_paths)),
          "LEAN_NUM_THREADS=1",str(native),str(lean.parent.parent),str(manifest),*(["--profile"] if profiling else [])]
    try:
        run_command(argv,root,label="history-"+variant,threads=1,max_group_rss=resident_broker.CAP,resource_floor=resident_broker.FLOOR,sample_interval=0.1)
    except Exception:
        if err.is_file():print(err.read_text(errors="replace")[-4000:],flush=True)
        raise
    elapsed=time.monotonic()-started
    categories=parse_exclusive_profile(err.read_bytes()) if profiling else {}
    print("Provisional exclusive profile (artifact checks pending) "+json.dumps({
        "profile_worker_seconds":elapsed,"exclusive_seconds":categories,"worker_stderr_sha":frontend.h(err)
    },sort_keys=True),flush=True)
    answers=[json.loads(line) for line in out.read_bytes().splitlines() if line.strip()]
    require(len(answers)==len(reqs),"profile actual worker receipt count")
    for answer,check in zip(answers,checks,strict=True):
        row,original,setup,source,plan,request=check
        require(set(answer)=={"source","ok","phaseNs"} and answer["source"]==request["source"]
                and answer["ok"] is True and len(answer["phaseNs"])==4
                and all(type(x) is int and x>=0 for x in answer["phaseNs"]),"invalid profile actual worker receipt")
        for flag,key in (("-o","olean"),("-i","ilean"),("-c","c")):
            p=Path(request[key]);require(p.resolve(strict=True)==p and p.is_file()
                and dict(sha=frontend.h(p),bytes=p.stat().st_size)==original["artifacts"][flag],
                "profile output differs from unprofiled actual compiler")
        for key in ("stdout","stderr"):
            p=Path(request[key])
            require(p.resolve(strict=True)==p and frontend.h(p)==original[key],
                    "profile changed actual compiler diagnostics")
        ledger.authenticate(plan)
        require(compiler.bind(setup)==row["setup"] and frontend.h(source)==row["source"],
                "profile actual source/setup changed")
    ledger.finish()
    require(compiler.bind(native)==native_receipt and compiler.bind(lean)==lean_receipt
            and files==frontend.manifest(),"profile toolchain/source seal changed")
    checked_driver(root);require_reviewed_source(sha,root=root)
    result=dict(profile_only=profiling,variant=variant,worker_binary=native_receipt,profile_seconds=elapsed,profile_total_seconds=time.monotonic()-profile_start,source_count=12,
        exact_artifacts=36,exact_diagnostics=12,exclusive_seconds=categories,
        actual_worker_profile_sha=frontend.h(err),actual_worker_stdout_sha=frontend.h(out),
        per_module_profile_phase_ns={name:a["phaseNs"] for name,a in zip(names,answers,strict=True)},
        per_module_unprofiled_phase_ns={r["module"]:r["phaseNs"] for r in reports},
        region_validation=dict(ledger.metrics),compiler=detected["sha"])
    print(("Actual exclusive resident frontend profile " if variant=="exclusive-profile" else "Actual resident frontend diagnostic ")+json.dumps(result,sort_keys=True),flush=True)
    return result


def main():
    sha=os.environ["APPROVED_HISTORY_SHA"]
    require_reviewed_source(sha,root=ROOT)
    frontend.trusted_trial_context(os.environ,approval="APPROVED_HISTORY_SHA")
    checked_driver(ROOT)
    require(os.getenv("CNLAW_HISTORY_PROFILE")=="true" and os.getenv("CNLAW_HISTORY_RESIDENT")=="true"
            and os.getenv("CNLAW_HISTORY_FULL_AB","false")=="false"
            and os.getenv("CNLAW_HISTORY_SHARED_SEAL","false")=="false",
            "separate reviewed profiling mode required")
    from verification.history_qualification import measure_history_compilation
    subprocess.run([sys.executable,"scripts/verification/generate_constitution_historical_corpus.py"],
                   cwd=ROOT,check=True)
    resolve_packages()
    modules=sample_modules(ROOT)
    result=measure_history_compilation(modules,root=ROOT,resident=True,profile=True)
    available=set(discover_embedded_articles(ROOT))
    audits=[Audit(ROOT/source_path_for_module(m),embedded=True) for m in modules]
    require(all(a.file in available for a in audits),"actual profile author embedded suite missing")
    started=time.monotonic();run_audits(audits,root=ROOT)
    checked_driver(ROOT);require_reviewed_source(sha,root=ROOT)
    print("Protected real author profile qualification "+json.dumps({
        "candidate":sha,"sample":modules,"original_embedded_proofs":len(audits),
        "embedded_seconds":time.monotonic()-started,
        "unprofiled_author_wall_seconds":result["author_compile_wall_seconds"],
        "diagnostic":result["resident"]["profile"],
        **({"native_command_ab":result["resident"]["native_command_ab"]} if "native_command_ab" in result["resident"] else {}),
        "complete_online_ci_still_required":True},sort_keys=True),flush=True)
