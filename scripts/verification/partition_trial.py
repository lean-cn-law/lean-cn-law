"""Real full-law CI partition producer/readers; ordinary final verification remains mandatory.

Only current approved manual workflow, same-run artifact hints. No PR→main cache.
"""
from __future__ import annotations
import argparse,hashlib,json,os,platform,re,shutil,stat,subprocess as sp,sys,tempfile,time,zipfile
from pathlib import Path as P
ROOT=P(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'scripts'))
from verification.partition_plan import split_graph,verify_partition
from verification import package_artifact_cache as pkg, verify
from check_term_import_cycles import HeaderCache
from lean_module_path import valid_module_name,source_path_for_module
MAX=8*2**30
sha=lambda b:hashlib.sha256(b).hexdigest()
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def git(*a):return sp.check_output(['git',*a],cwd=ROOT)
# A hosted image revision is not an ABI. Only Lean module pieces and
# generated C are transported (package_artifact_cache.SUFFIXES explicitly
# excludes native objects/executables/libraries). Verify real runtime bytes
# and loader dependencies; native compilation/linking remains local.
def loader_paths(lines):
    """Resolve only concrete loader entries; addresses are ASLR, not ABI."""
    result=[]
    for raw in lines:
        line=raw.strip()
        if line=="statically linked":continue
        if re.fullmatch(r"linux-vdso\.so\.1\s+\(0x[0-9a-f]+\)",line):continue
        matched=re.fullmatch(r"(?:(\S+)\s+=>\s+)?(/\S+)\s+\(0x[0-9a-f]+\)",line)
        if not matched:raise ValueError("unresolved runtime loader dependency")
        result.append(matched.group(2))
    if not lines:raise ValueError("empty loader report")
    return result

def canonical_runtime_path(path, roots):
    p=P(path).resolve(strict=True)
    for label,base in roots:
        if p.is_relative_to(base):return label+"/"+p.relative_to(base).as_posix()
    raise ValueError("unrecognized runtime library location")

def loader_search(roots, env):
    if any(env.get(k) for k in ("LD_PRELOAD","LD_AUDIT")):
        raise ValueError("nonstandard runtime loader environment")
    # setup-python legitimately adds its hosted Python lib directory. The
    # exact order and canonical location are part of the fingerprint; any
    # actual resolved dependency from that directory is hashed below.
    raw=env.get("LD_LIBRARY_PATH","")
    if not raw:return []
    rows=[]
    for item in raw.split(":"):
        p=P(item)
        if not item or not p.is_absolute() or not p.is_dir():
            raise ValueError("invalid runtime loader search directory")
        rows.append(canonical_runtime_path(p,roots))
    return rows

def loader_fingerprint(prefix, runtime, roots):
    result={}
    base=prefix.resolve(strict=True)
    for f in runtime:
        # Only installed, authenticated toolchain ELF files; never run ldd
        # on a producer artifact or a path obtained from a packet.
        if not f.resolve(strict=True).is_relative_to(base):
            raise ValueError("runtime binary escapes installed toolchain")
        with f.open("rb") as stream:
            if stream.read(4)!=b"\x7fELF":continue
        row=sp.check_output(["ldd",str(f)],cwd=ROOT,text=True).splitlines()
        libs={}
        for path in loader_paths(row):
            key=canonical_runtime_path(path,roots);h=digest(P(path))
            if key in libs and libs[key]!=h:raise ValueError("ambiguous runtime library")
            libs[key]=h
        result[f.relative_to(prefix).as_posix()]=libs
    if not result:raise ValueError("no authenticated ELF runtime")
    return result

def native_package_diagnostic(path, file_sha):
    """Installed package metadata only; never changes the ABI fingerprint."""
    row={"path":str(path),"sha":file_sha,"packages":[]}
    try:
        owners=sp.check_output(["dpkg-query","-S",str(path)],text=True,
                               stderr=sp.DEVNULL,timeout=3)
        packages=set()
        for line in owners.splitlines():
            names,sep,owned_path=line.partition(": ")
            if sep and owned_path==str(path):
                packages.update(name for name in names.split(", ")
                                if re.fullmatch(r"[a-z0-9][a-z0-9+.-]*(?::[a-z0-9-]+)?",name))
        for name in sorted(packages):
            version=sp.check_output(["dpkg-query","-W",
                "-f=${binary:Package}\t${Version}\t${Architecture}\t${db:Status-Abbrev}",name],
                text=True,stderr=sp.DEVNULL,timeout=3).strip().split("\t")
            if len(version)==4:
                row["packages"].append(dict(zip(("package","version","architecture","status"),version)))
        row["metadata"]="reported" if row["packages"] else "unowned"
    except (OSError,sp.SubprocessError):
        row["metadata"]="unavailable"
    return row


def runtime_abi(prefix, runtime):
    env=os.environ
    if platform.system()!="Linux":raise ValueError("unsupported partition platform")
    roots=[("toolchain",prefix.resolve(strict=True)),
           ("system",P("/usr/lib").resolve(strict=True))]
    for label,path in (("system-lib64",P("/usr/lib64")),("system-local",P("/usr/local/lib")),
                       ("hosted-toolcache",P("/opt/hostedtoolcache"))):
        if path.is_dir():roots.append((label,path.resolve(strict=True)))
    search=loader_search(roots,env)
    # These binaries are local, never transferred. Include actual compiler
    # and linker bytes when present, without recording runner-local paths.
    tools={}
    package_diagnostics={}
    for name in ("cc","c++","clang","clang++","ld","ar","as","ld.lld","leanc"):
        p=shutil.which(name)
        if p:
            path=P(p).resolve(strict=True)
            tools[name]=digest(path)
            if name in {"ar","as","ld"}:
                package_diagnostics[name]=native_package_diagnostic(path,tools[name])
    print("Partition native tool package diagnostics",json.dumps(
        {"image":env["ImageOS"]+"@"+env["ImageVersion"],"tools":package_diagnostics},
        sort_keys=True),flush=True)
    return {"os":env["ImageOS"],"os_release":digest(P("/etc/os-release")),
            "system":platform.system(),"machine":platform.machine(),
            "libc":list(platform.libc_ver()),"loader":loader_fingerprint(prefix,runtime,roots),
            "loader_search":search,"native_tools":tools,
            "flags":{k:env.get(k,"") for k in (
                "CC","CXX","CFLAGS","CXXFLAGS","CPPFLAGS","LDFLAGS","LEAN_CC",
                "LEAN_CFLAGS","LEAN_LDFLAGS","LEAN_PATH","LEAN_SRC_PATH")}}

class PartitionABIIncompatible(ValueError):
    """Exact run/source/toolchain identity, but incompatible local ABI."""


def abi_differences(received, expected, prefix="abi"):
    """Report exact differing fingerprint paths; hashes remain diagnostic."""
    if isinstance(received,dict) and isinstance(expected,dict):
        for name in sorted(set(received)|set(expected)):
            yield from abi_differences(received.get(name),expected.get(name),f"{prefix}.{name}")
    elif received!=expected:
        def fingerprint(value):
            if isinstance(value,str) and re.fullmatch(r"[0-9a-f]{64}",value):
                return value
            return None
        yield {"field":prefix,"recorded_sha":fingerprint(received),"local_sha":fingerprint(expected)}


def assert_identity(received, expected, received_phase, expected_phase):
    if received!=expected or received_phase!=expected_phase:
        keys=set(received)|set(expected)
        mismatched=sorted(k for k in keys if received.get(k)!=expected.get(k))
        print("Partition mismatched identity fields",mismatched,flush=True)
        if (received_phase==expected_phase and set(received)==set(expected)
                and mismatched==["abi"] and isinstance(received["abi"],dict)
                and isinstance(expected["abi"],dict)
                and set(received["abi"])==set(expected["abi"])):
            print("Partition incompatible ABI fingerprint",json.dumps(
                list(abi_differences(received["abi"],expected["abi"])),sort_keys=True),flush=True)
            raise PartitionABIIncompatible("cross-run/source/runtime receipt: ABI incompatible")
        raise ValueError("cross-run/source/runtime receipt")


def identity():
    env=os.environ
    if env['GITHUB_EVENT_NAME']!='workflow_dispatch' or env['GITHUB_REPOSITORY']!='lean-cn-law/lean-cn-law':
        raise ValueError('not an approved manual run')
    commit=git('rev-parse','HEAD').decode().strip()
    if commit!=env['GITHUB_SHA'] or commit!=env['APPROVED_PARTITION_SHA']:
        raise ValueError('reviewed commit mismatch')
    if git('diff','--name-only','HEAD','--','*.lean','lean-toolchain','lakefile.toml','lakefile.lean','lake-manifest.json').strip() or git('ls-files','--others','--exclude-standard','-z','--','*.lean'):
        raise ValueError('project source changed')
    prefix=P(sp.check_output(['lean','--print-prefix'],cwd=ROOT).decode().strip())
    runtime=[prefix/'bin/lean',prefix/'bin/lake',prefix/'lib/lean/Init.olean',*sorted((prefix/'lib').glob('libLean*')),*sorted((prefix/'lib/lean').glob('liblean*'))]
    return {'repo':env['GITHUB_REPOSITORY_ID'],'run':env['GITHUB_RUN_ID'],'attempt':env['GITHUB_RUN_ATTEMPT'],
            'commit':commit,'tree':git('rev-parse','HEAD^{tree}').decode().strip(),
            'package_identity':pkg.identity(ROOT),'runtime':{f.relative_to(prefix).as_posix():digest(f) for f in runtime},
            'version':sp.check_output(['lean','--version'],cwd=ROOT).decode().strip(),
            'abi':runtime_abi(prefix,runtime)}
from verification.ci_build_resources import ADMISSION, ResourceStop, memory_snapshot, run_command, recover_batch, wait_admission, verify_stock

def run(args, *, label="build", threads=1, allow_stale=False, completed=None):
    extra = {} if completed is None else {"completed":completed}
    return run_command(args,ROOT,label=label,threads=threads,allow_stale=allow_stale,**extra)

def batches(modules, *, limit=48):
    row=[];used=0
    for m in modules:
        if not valid_module_name(m):raise ValueError('noncanonical module '+m)
        target='+'+m+':olean';size=len(target.encode())+1
        if row and (used+size>65536 or len(row)>=limit):
            yield row;row=[];used=0
        row.append(target);used+=size
    if row:yield row

def ordered_modules(modules,plan):
    # Real native graph: dependencies within this owner precede its consumers.
    selected=set(modules);done=set();order=[]
    def visit(m):
        if m in done:return
        done.add(m)
        for d in sorted(set(plan['graph'][m])&selected):visit(d)
        order.append(m)
    for m in sorted(selected):visit(m)
    return order

def build(modules, *, stock=False, label='build', maximum_threads=2, limit=48, resume=False):
    if stock and resume:raise ValueError('stock validation cannot complete stale targets')
    if not modules:return
    if stock:
        # Final stock validation remains mandatory and ordinary. A genuine
        # nonzero status is fatal, not a cache miss hidden by a retry.
        for row in batches(modules,limit=2000):
            verify_stock(row,lambda targets:run(['lake','--no-build','--no-cache','build',*targets],
                label=label+'-stock',threads=1))
        return
    started=time.monotonic();threads=maximum_threads;deadline=started+40*60
    stale_checks=ordinary_calls=0
    promoted=False;resource_stops=0;clean=[];sample={}
    def execute(row,cap,check):
        nonlocal stale_checks,ordinary_calls,resource_stops
        try:
            if check:
                rc=run(['lake','--no-build','--no-cache','--rehash','build',*row],
                       label=label+'-resume-check',threads=1,allow_stale=True)
                if rc==3:stale_checks+=1
                return rc
            ordinary_calls+=1
            extra = {"completed":sample} if not resume and not promoted and cap==1 and maximum_threads>1 else {}
            return run(['lake','--no-cache','build',*row],label=label,threads=cap,**extra)
        except ResourceStop:
            resource_stops+=1
            raise
    for row in batches(modules,limit=limit):
        wait_admission()
        # Only fresh ordinary batches can re-admit the original ceiling. Two
        # actual serial successes (not stock replay or recovery) must leave
        # enough headroom for the conservatively scaled observed entire group.
        # A second stop never receives another promotion in this phase.
        if threads==1 and not promoted and resource_stops==1 and len(clean)==2:
            budget=ADMISSION+maximum_threads*max(x["peak_rss_sum"] for x in clean)
            available=memory_snapshot()["available"]
            if (available is not None and available>=budget and
                    all(x["min_free_bytes"]>=budget for x in clean)):
                threads=maximum_threads;promoted=True
                print("Partition re-admitted original thread ceiling",threads,"available",available,"budget",budget,flush=True)
        previous=threads;calls=ordinary_calls;sample.clear()
        threads=recover_batch(row,threads,execute,resume=resume,deadline=deadline)
        if (not promoted and previous==threads==1 and ordinary_calls==calls+1 and
                sample.get("peak_compiler_count")==1 and sample.get("peak_rss_sum",0)>0):
            clean=(clean+[dict(sample)])[-2:]
        else:clean=[]
    if resume:
        print('Partition verified seed local completion',json.dumps(dict(
            label=label,stale_checks=stale_checks,ordinary_calls=ordinary_calls,
            elapsed=round(time.monotonic()-started,3))),flush=True)

def resolve_packages():
    # Same actual Lake package-loader precondition as package_artifact_cache.
    run(['lake','env','lean','--version'])
    for name,rev in pkg.locked_packages(ROOT).items():
        if pkg.verified_package(ROOT,name,rev) is None:
            raise ValueError('unverified pinned package '+name)
def partition_targets():
    """Original ordinary targets plus actual registered discovery support.

    Warm these same proof modules with the stock partition build; NormVerify
    still builds and reads its exact independent discovery environments.
    """
    from verification.norm_verify_generation import (
        load_registrations, registered_reviewer_modules, comparison_contracts,
    )
    registrations=load_registrations(root=ROOT)
    reviewers=registered_reviewer_modules(registrations)
    _, adapters=comparison_contracts(registrations)
    support=set(reviewers)|set(adapters)|{'CnLawNormVerify.Discovery'}
    for m in support:
        source=ROOT/source_path_for_module(m)
        if not source.is_file() or not pkg.no_links(ROOT,source):
            raise ValueError('missing or linked registered discovery support '+m)
    return sorted(set(verify.project_lean_modules())|support)


def discover():
    targets=partition_targets();tracked={x.decode() for x in git('ls-files','-z','--','*.lean').split(b'\0') if x}
    read=HeaderCache(prefer_native=True);pending=set(targets);graph={};external=set();weights={}
    while pending:
        modules=sorted(pending);pending=set()
        paths=[source_path_for_module(m).as_posix() for m in modules]
        if not all(q in tracked and (ROOT/q).is_file() and pkg.no_links(ROOT,ROOT/q) for q in paths):
            raise ValueError('missing actual project source')
        rows=read.read(ROOT,paths,{})
        for m,q,imports in zip(modules,paths,rows,strict=True):
            deps=set()
            for name in imports:
                if not valid_module_name(name):
                    raise ValueError('unrecognized actual import name '+name)
                path=source_path_for_module(name).as_posix()
                if path in tracked:
                    deps.add(name)
                    if name not in graph:pending.add(name)
                else:external.add(name)
            graph[m]=deps;weights[m]=max(1,(ROOT/q).stat().st_size)
        pending-=graph.keys()
    groups=split_graph(targets,graph,weights,{'CnLaw','Main'})
    return {'targets':targets,'graph':{k:sorted(v) for k,v in graph.items()},'groups':groups,'external':sorted(external)}
def validate_plan(plan):
    if partition_targets()!=plan['targets']:
        raise ValueError('original core target inventory changed')
    if any(not valid_module_name(m) for m in plan['graph']):
        raise ValueError('invalid project module name')
    verify_partition(plan['targets'],{k:set(v) for k,v in plan['graph'].items()},plan['groups'])
def package_targets(plan):
    # Exact external import owners. Core Lean/Std modules are provided by the
    # authenticated pinned toolchain, never copied from a project artifact.
    owners={}
    for name,rev in pkg.locked_packages(ROOT).items():
        q,sources=pkg.verified_package(ROOT,name,rev)
        for module in sources:
            owners.setdefault(module,[]).append(name)
    prefix=P(sp.check_output(['lean','--print-prefix'],cwd=ROOT).decode().strip())
    target=[]
    for m in plan['external']:
        path=source_path_for_module(m).with_suffix('').as_posix()
        if path in owners:
            if len(owners[path])!=1:raise ValueError('ambiguous package source '+m)
            target.append(m)
        elif not (prefix/'lib/lean'/P(path+'.olean')).is_file():
            raise ValueError('unresolved external import '+m)
    return target
def allowed(m):
    stem=source_path_for_module(m).with_suffix('').as_posix()
    return {f'{tree}/{stem}{suffix}' for tree,ss in pkg.SUFFIXES.items() for suffix in ss}
def project_rows(modules):
    rows={}
    for m in modules:
        fs={q:ROOT/'.lake/build'/q for q in allowed(m) if (ROOT/'.lake/build'/q).is_file()}
        stem=source_path_for_module(m).with_suffix('').as_posix()
        if not {f'lib/lean/{stem}{s}' for s in ('.olean','.olean.hash','.trace')}<=fs.keys():
            raise ValueError('missing ordinary module artifacts '+m)
        for q,p in fs.items():
            if not pkg.no_links(ROOT,p):raise ValueError('linked artifact')
            rows['project/'+q]=p
    return rows
def packet(path,ident,phase,plan,files,producer=None,actual_parent=None):
    entries={q:{'sha':digest(p),'size':p.stat().st_size} for q,p in files.items()}
    if sum(x['size'] for x in entries.values())>MAX:raise ValueError('artifact budget exceeded')
    rec={'identity':ident,'phase':phase,'plan':plan,'files':entries,'producer_sha':producer,
         'runner_image':os.environ['ImageOS']+'@'+os.environ['ImageVersion']}
    if actual_parent is not None:
        if phase not in ('left','right') or not re.fullmatch(r'[0-9a-f]{64}',actual_parent):
            raise ValueError('invalid actual parent digest')
        rec['parent_sha']=actual_parent
    with zipfile.ZipFile(path,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=1) as z:
        z.writestr('receipt.json',json.dumps(rec,sort_keys=True))
        for q,p in sorted(files.items()):z.write(p,q)
    if path.stat().st_size>MAX or any(digest(p)!=entries[q]['sha'] for q,p in files.items()):
        raise ValueError('artifact changed while exporting')
def read_packet(path,ident,phase,stage,*,plan_validator=None):
    if path.stat().st_size>MAX:raise ValueError('archive exceeds budget')
    with zipfile.ZipFile(path) as z:
        info=z.infolist();names=z.namelist()
        if len(names)!=len(set(names)) or any(i.is_dir() or stat.S_ISLNK(i.external_attr>>16) for i in info):
            raise ValueError('invalid archive entries')
        if sum(i.file_size for i in info)>MAX or z.getinfo('receipt.json').file_size>32*2**20:
            raise ValueError('archive expands beyond budget')
        rec=json.loads(z.read('receipt.json'));plan=rec['plan']
        if 'parent_sha' in rec and (phase not in ('left','right') or
                not isinstance(rec['parent_sha'],str) or not re.fullmatch(r'[0-9a-f]{64}',rec['parent_sha'])):
            raise ValueError('invalid actual parent digest')
        print('Partition source image',rec['runner_image'],'local image',
              os.environ['ImageOS']+'@'+os.environ['ImageVersion'],flush=True)
        incompatible=None
        try:
            assert_identity(rec['identity'],ident,rec['phase'],phase)
        except PartitionABIIncompatible as error:
            # Still validate the exact plan and archive metadata; never read or
            # extract an incompatible package/project object's bytes.
            incompatible=error
        (plan_validator or validate_plan)(plan)
        admissible=set().union(*(allowed(m) for m in plan['groups'][phase]))
        rows=rec['files']
        if set(names)!={'receipt.json'}|set(rows):raise ValueError('archive inventory mismatch')
        for q,v in rows.items():
            # Package snapshot names are checked again by the original cache
            # reader. Reject path escapes and extra data before extraction.
            parts=P(q).parts
            if not parts or P(q).is_absolute() or '..' in parts or '\\' in q:
                raise ValueError('artifact path escape')
            if q.startswith('project/'):
                if q[len('project/'):] not in admissible:raise ValueError('unexpected project artifact')
            elif phase!='common' or not q.startswith('packages/'):
                raise ValueError('unexpected archive payload')
            if not isinstance(v,dict) or set(v)!={'size','sha'} or not isinstance(v['sha'],str) or not re.fullmatch(r'[0-9a-f]{64}',v['sha']):raise ValueError('invalid artifact receipt')
            if type(v['size']) is not int or v['size']!=z.getinfo(q).file_size:raise ValueError('size mismatch')
            if incompatible is not None:continue
            t=stage/q;t.parent.mkdir(parents=True,exist_ok=True)
            with z.open(q) as src,t.open('xb') as dst:shutil.copyfileobj(src,dst,length=2**20)
            if digest(t)!=v['sha']:raise ValueError('artifact digest mismatch')
        # Every owner must have a real complete ordinary Lake trace.
        for m in plan['groups'][phase]:
            stem=source_path_for_module(m).with_suffix('').as_posix()
            if not all('project/lib/lean/'+stem+s in rows for s in ('.olean','.olean.hash','.trace')):
                raise ValueError('incomplete project bundle')
        if incompatible is not None:
            # Only the fully validated envelope is available; no artifact was
            # read or extracted on this path. Never install this receipt.
            incompatible.validated_receipt=rec
            raise incompatible
    return rec
def install_projects(stage,rec):
    pairs=[]
    for q,row in rec['files'].items():
        if not q.startswith('project/'):continue
        dest=ROOT/'.lake/build'/q[len('project/'):]
        if not pkg.no_links(ROOT,dest) or (dest.exists() and (not dest.is_file() or digest(dest)!=row['sha'])):
            raise ValueError('existing project artifact conflict')
        pairs.append((stage/q,dest))
    for src,dest in pairs:
        if not dest.exists():
            if not pkg.safe_copy(src,ROOT,dest):raise ValueError('cannot stage artifact')
def install_packages(stage,rec):
    snapshot=stage/'packages'
    # Validate package snapshot content through the existing exact locked
    # checkout/source/complete-bundle logic, before any project copy.
    receipt=json.loads((snapshot/'receipt.json').read_text('utf8'))
    expected={'packages/receipt.json'}
    groups={}
    for row in receipt['files']:
        name,module,relative,h=(row[k] for k in ('package','module','artifact','sha256'))
        if not pkg.NAME.fullmatch(name) or relative not in set(pkg.artifact_names(module)):
            raise ValueError('invalid package module receipt')
        key='packages/objects/'+name+'/'+relative
        if key in expected or key not in rec['files'] or rec['files'][key]['sha']!=h:
            raise ValueError('package inventory mismatch')
        expected.add(key);groups.setdefault((name,module),{})[relative]=h
    if expected!={q for q in rec['files'] if q.startswith('packages/')}:
        raise ValueError('extra package payload')
    if not all(pkg.module_bundle_complete(module,files) for (_,module),files in groups.items()):
        raise ValueError('incomplete package module bundle')
    count=pkg.restore_snapshot(ROOT,snapshot)
    if count!=len(receipt['files']):raise ValueError('incomplete locked package restore')
def verify_restored_projects(rec):
    """All transported project pieces must remain the exact producer bytes."""
    shared=project_rows(rec['plan']['groups'][rec['phase']])
    expected={q:v['sha'] for q,v in rec['files'].items() if q.startswith('project/')}
    actual={q:digest(p) for q,p in shared.items()}
    if actual!=expected:
        # Distinguish actual compiler products from Lake bookkeeping in the
        # diagnostic only. Either kind still fails the identical byte gate.
        changed=[]
        owners={'project/'+rel:module for module in rec['plan']['groups'][rec['phase']]
                for rel in allowed(module)}
        for q in sorted(expected.keys()|actual.keys()):
            if expected.get(q)==actual.get(q):continue
            kind='lake-metadata' if q.endswith(('.trace','.hash')) else 'compiler-artifact'
            changed.append(dict(path=q,kind=kind,expected=expected.get(q),actual=actual.get(q)))
        for row in changed[:64]:
            module=owners.get(row['path'])
            if module is None:continue
            relative=source_path_for_module(module)
            source=ROOT/relative
            row.update(module=module,source=relative.as_posix(),source_expected=None,source_actual=None)
            # Bind diagnostics to the unchanged verified source commit. The
            # source text itself is never printed. Missing diagnostic input
            # cannot turn an artifact rejection into success.
            if pkg.no_links(ROOT,source) and source.is_file():
                row['source_actual']=digest(source)
            commit=rec.get('identity',{}).get('commit')
            if isinstance(commit,str) and re.fullmatch(r'[0-9a-f]{40}',commit):
                try:row['source_expected']=sha(git('show',commit+':'+relative.as_posix()))
                except (OSError,sp.CalledProcessError):pass
        from collections import Counter
        print('Partition restored project byte drift',json.dumps(dict(
            phase=rec['phase'],counts=dict(Counter(row['kind'] for row in changed)),
            differences=changed[:64],omitted=max(0,len(changed)-64)),sort_keys=True),flush=True)
        raise ValueError(rec['phase']+' build output changed')

def complete_restored_targets(modules,receipts):
    """Complete omitted local native dependencies, never import native objects.

    Call only after exact same-run source/runtime/ABI/plan and pinned package
    receipts are verified and installed. The stock rehash probe can return
    the official stale status 3, in which case ordinary Lake completes the
    exact requested targets (including their local native dependencies).
    Final stock cannot return stale; no transported project piece may change.
    """
    build(modules,label='restored-local',maximum_threads=1,limit=2000,resume=True)
    build(modules,stock=True,label='restored-final')
    for rec in receipts:verify_restored_projects(rec)

def receive_partition(path,ident,phase,stage):
    """The packet is either locally usable or a validated metadata-only hint."""
    try:
        return read_packet(path,ident,phase,stage),True
    except PartitionABIIncompatible as error:
        # The exception raised directly by assert_identity has no validated
        # envelope. Only read_packet can attach one after checking metadata.
        if not hasattr(error,'validated_receipt'):raise
        return error.validated_receipt,False


def complete_local_partition(plan,phases):
    """Incompatible images cannot share outputs: rebuild exact pinned sources."""
    if discover()!=plan:
        raise ValueError('different actual local partition plan')
    print('Partition incompatible ABI; no project/package artifacts imported; ordinary local build',flush=True)
    external=package_targets(plan)
    build(external,label='partition-abi-local-packages',maximum_threads=3,limit=12)
    for phase in phases:
        build(ordered_modules(plan['groups'][phase],plan),label='partition-abi-local-'+phase,
              maximum_threads=2,limit=48)
    targets=sorted(set(external).union(*(plan['groups'][phase] for phase in phases)))
    build(targets,stock=True,label='partition-abi-local-stock')


def assemble_partition(stage,rec,common_usable,parts,*,common_stage=None,plan_checked=False):
    """Reuse a child only with its authenticated, compatible common parent."""
    plan=rec['plan'];phases=('common','left','right')
    if not common_usable:
        complete_local_partition(plan,phases)
        return
    missing=[part['phase'] for _,part,usable in parts if not usable]
    # A mixed ABI assembly is still ordinary local compilation of the
    # missing exact source owners. Independently rediscover before installation.
    if missing and not plan_checked and discover()!=plan:
        raise ValueError('different actual local partition plan')
    parent_stage=common_stage if common_stage is not None else stage/'common'
    install_packages(parent_stage,rec)
    external=set(package_targets(plan))
    if common_stage is not None and external:
        # In the recovered-parent lane, finish omitted *local* package
        # native libraries before any project packet is installed. Otherwise
        # the first mixed ordinary build may invalidate project traces by
        # building a package's native dependencies after project import.
        # No native artifacts are transported. Same pinned package source,
        # actual ordinary build and final stock remain mandatory.
        complete_restored_targets(sorted(external),[])
        if set(package_targets(plan))!=external or identity()!=rec['identity']:
            raise ValueError('source runtime changed during local package completion')
    install_projects(parent_stage,rec)
    retained=[rec]
    for sr,part,usable in parts:
        if usable:
            install_projects(sr,part);retained.append(part)
    warm=sorted(external.union(*(plan['groups'][part['phase']] for part in retained)))
    complete_restored_targets(warm,retained)
    if missing:
        print('Partition mixed ABI; rebuilding only incompatible owners',json.dumps(missing),flush=True)
        for phase in missing:
            build(ordered_modules(plan['groups'][phase],plan),label='partition-abi-local-'+phase,
                  maximum_threads=2,limit=48)
        build(sorted(external.union(*(plan['groups'][phase] for phase in phases))),
              stock=True,label='partition-mixed-final-stock')
        for part in retained:verify_restored_projects(part)


def export_common(path,ident,plan,stage,origin=None):
    """Seal the already ordinary-stock-checked common projects and packages."""
    external=package_targets(plan)
    files=project_rows(plan['groups']['common'])
    modules=pkg.query_modules(ROOT,external+plan['groups']['common'])|{source_path_for_module(m).with_suffix('').as_posix() for m in external}
    print('Partition package closure candidates',len(modules),flush=True)
    snapshot=stage/'packages';count=pkg.save_snapshot(ROOT,snapshot,modules)
    if count==0:raise ValueError('no verified reusable package artifacts')
    print('Partition verified package artifact count',count,flush=True)
    files.update({'packages/'+q.relative_to(snapshot).as_posix():q for q in snapshot.rglob('*') if q.is_file()})
    packet(path,ident,'common',plan,files,origin)


def actual_parent(part,origin):
    # Older packets are admissible only against the original parent. New
    # replacement chains must explicitly name the exact bytes used to build.
    return part.get('parent_sha',origin)


def receive_children(common_path, lanes, replacements, ident, stage):
    """Validate all envelopes and actual parent chains before any install."""
    origin=digest(common_path)
    rec,compatible=receive_partition(common_path,ident,'common',stage/'common')
    plan=rec['plan'];parts=[];eligible=[]
    for phase,path in lanes:
        sr=stage/phase;part,usable=receive_partition(path,ident,phase,sr)
        if part['plan']!=plan or part['producer_sha']!=origin:
            raise ValueError('different dependency plan/producer')
        parent=actual_parent(part,origin)
        replacement=replacements.get(phase)
        parent_verified=parent==origin
        if replacement is not None:
            replacement_stage=stage/(phase+'-common')
            local,local_usable=receive_partition(replacement,ident,'common',replacement_stage)
            replacement_sha=digest(replacement)
            if (local['plan']!=plan or local['producer_sha']!=origin or
                    part.get('parent_sha')!=replacement_sha or
                    part['identity']!=local['identity']):
                raise ValueError('different actual replacement parent')
            parent_verified=local_usable
            if usable and local_usable:
                eligible.append((replacement_stage,local,replacement_sha))
        parts.append((sr,part,usable and parent_verified,parent))
    if compatible:
        return rec,True,stage/'common',[(sr,part,usable and parent==origin)
            for sr,part,usable,parent in parts],False
    if eligible:
        # Each side is admitted only against the exact selected common bytes.
        # A second independently rebuilt parent is not interchangeable, even
        # with the same image, source, plan or declared ABI.
        parent_stage,local,chosen=eligible[0]
        if discover()!=plan:raise ValueError('different actual local partition plan')
        if identity()!=ident:raise ValueError('source runtime changed')
        print('Partition selected exact rebuilt common parent',chosen,flush=True)
        return local,True,parent_stage,[(sr,part,usable and parent==chosen)
            for sr,part,usable,parent in parts],True
    return rec,False,stage/'common',[(sr,part,False) for sr,part,_,_ in parts],False


def main():
    p=argparse.ArgumentParser();p.add_argument('phase',choices=('common','left','right','assemble'))
    p.add_argument('paths',nargs='+',type=P)
    p.add_argument('--optional-core-seed',action='store_true',
                   help='reject an incompatible common parent instead of rebuilding it before ordinary Core')
    p.add_argument('--replacement-common',type=P,help='seal a child locally rebuilt common parent')
    p.add_argument('--left-common',type=P)
    p.add_argument('--right-common',type=P)
    a=p.parse_args()
    if a.optional_core_seed and a.phase!='assemble':p.error('optional Core seed requires assemble')
    if a.replacement_common is not None and a.phase not in ('left','right'):
        p.error('replacement common requires a child build')
    if (a.left_common is not None or a.right_common is not None) and a.phase!='assemble':
        p.error('replacement parents require assemble')
    ident=identity();resolve_packages()
    stage=P(tempfile.mkdtemp(prefix='partition-',dir=ROOT/'.lake'))
    if a.phase=='common':
        out,=a.paths;plan=discover();validate_plan(plan);external=package_targets(plan)
        print('Partition discovered actual plan',json.dumps({
            'targets':len(plan['targets']),'project':len(plan['graph']),
            'groups':{k:len(v) for k,v in plan['groups'].items()},
            'external_direct':len(plan['external']),'package_targets':len(external)}),flush=True)
        build(external,label='package-dependencies',maximum_threads=3,limit=12)
        build(external,stock=True,label='package-dependencies')
        build(ordered_modules(plan['groups']['common'],plan),
              label='shared-project',maximum_threads=2,limit=48)
        build(sorted(set(external)|set(plan['groups']['common'])),stock=True)
        export_common(out,ident,plan,stage)
        try:read_packet(out,{**ident,'tree':'incorrect-source-control'},'common',stage/'negative')
        except ValueError as error:
            if str(error)!='cross-run/source/runtime receipt':raise
        else:raise AssertionError('real wrong-source receipt was admitted')
        print('Real producer packet wrong-source identity rejected',flush=True)
    elif a.phase in ('left','right'):
        incoming,out=a.paths;rec,compatible=receive_partition(incoming,ident,'common',stage);plan=rec['plan']
        if compatible:
            install_packages(stage,rec);install_projects(stage,rec)
            complete_restored_targets(sorted(set(package_targets(plan))|set(plan['groups']['common'])),[rec])
            build(ordered_modules(plan['groups'][a.phase],plan),label=a.phase+'-project',maximum_threads=2,limit=48);build(plan['groups'][a.phase],stock=True,label=a.phase)
            # A shared artifact may not be rebuilt or changed after validation.
            verify_restored_projects(rec)
        else:
            complete_local_partition(plan,('common',a.phase))
            if a.replacement_common is not None:
                export_common(a.replacement_common,ident,plan,stage,digest(incoming))
        if a.replacement_common is not None:
            parent=digest(incoming) if compatible else digest(a.replacement_common)
            packet(out,ident,a.phase,plan,project_rows(plan['groups'][a.phase]),digest(incoming),parent)
        else:
            packet(out,ident,a.phase,plan,project_rows(plan['groups'][a.phase]),digest(incoming))
    else:
        common,left,right=a.paths
        replacements={phase:path for phase,path in [('left',a.left_common),('right',a.right_common)]
                      if path is not None}
        rec,compatible,parent_stage,parts,replaced=receive_children(
            common,[('left',left),('right',right)],replacements,ident,stage)
        plan=rec['plan']
        if a.optional_core_seed and not compatible:
            # The original validation has rejected the common ABI, checked
            # all envelopes and parent identities, and installed no payload.
            # The optional Core caller has its existing cache restore and
            # mandatory ordinary build/proof gates. Do not mark a seed usable
            # by cold rebuilding it ahead of that ordinary path.
            if discover()!=plan:raise ValueError('different actual local partition plan')
            if identity()!=ident:raise ValueError('source runtime changed')
            raise PartitionABIIncompatible('optional Core seed rejected: incompatible common ABI; use ordinary Core cache and verification')
        if replaced:
            assemble_partition(stage,rec,compatible,parts,common_stage=parent_stage,plan_checked=True)
        else:
            assemble_partition(stage,rec,compatible,parts)
        print('PARTITION SEED VERIFIED; ordinary full core verification must still run',flush=True)
    if identity()!=ident:raise ValueError('source runtime changed')
if __name__=='__main__':main()
