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
            'image':(env['ImageOS']+'@'+env['ImageVersion']),'machine':platform.machine()}
from verification.ci_build_resources import run_command, recover_batch, wait_admission, verify_stock

def run(args, *, label="build", threads=1, allow_stale=False):
    return run_command(args,ROOT,label=label,threads=threads,allow_stale=allow_stale)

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

def build(modules, *, stock=False, label='build', maximum_threads=2, limit=48):
    if not modules:return
    if stock:
        # Final stock validation remains mandatory and ordinary. A genuine
        # nonzero status is fatal, not a cache miss hidden by a retry.
        for row in batches(modules,limit=2000):
            verify_stock(row,lambda targets:run(['lake','--no-build','--no-cache','build',*targets],
                label=label+'-stock',threads=1))
        return
    threads=maximum_threads;deadline=time.monotonic()+40*60
    def execute(row,cap,check):
        if check:
            return run(['lake','--no-build','--no-cache','--rehash','build',*row],
                       label=label+'-resume-check',threads=1,allow_stale=True)
        return run(['lake','--no-cache','build',*row],label=label,threads=cap)
    for row in batches(modules,limit=limit):
        wait_admission()
        threads=recover_batch(row,threads,execute,deadline=deadline)

def resolve_packages():
    # Same actual Lake package-loader precondition as package_artifact_cache.
    run(['lake','env','lean','--version'])
    for name,rev in pkg.locked_packages(ROOT).items():
        if pkg.verified_package(ROOT,name,rev) is None:
            raise ValueError('unverified pinned package '+name)
def discover():
    targets=sorted(verify.project_lean_modules());tracked={x.decode() for x in git('ls-files','-z','--','*.lean').split(b'\0') if x}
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
    if sorted(verify.project_lean_modules())!=plan['targets']:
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
def packet(path,ident,phase,plan,files,producer=None):
    entries={q:{'sha':digest(p),'size':p.stat().st_size} for q,p in files.items()}
    if sum(x['size'] for x in entries.values())>MAX:raise ValueError('artifact budget exceeded')
    rec={'identity':ident,'phase':phase,'plan':plan,'files':entries,'producer_sha':producer}
    with zipfile.ZipFile(path,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=1) as z:
        z.writestr('receipt.json',json.dumps(rec,sort_keys=True))
        for q,p in sorted(files.items()):z.write(p,q)
    if path.stat().st_size>MAX or any(digest(p)!=entries[q]['sha'] for q,p in files.items()):
        raise ValueError('artifact changed while exporting')
def read_packet(path,ident,phase,stage):
    if path.stat().st_size>MAX:raise ValueError('archive exceeds budget')
    with zipfile.ZipFile(path) as z:
        info=z.infolist();names=z.namelist()
        if len(names)!=len(set(names)) or any(i.is_dir() or stat.S_ISLNK(i.external_attr>>16) for i in info):
            raise ValueError('invalid archive entries')
        if sum(i.file_size for i in info)>MAX or z.getinfo('receipt.json').file_size>32*2**20:
            raise ValueError('archive expands beyond budget')
        rec=json.loads(z.read('receipt.json'));plan=rec['plan']
        if rec['identity']!=ident or rec['phase']!=phase:raise ValueError('cross-run/source/runtime receipt')
        validate_plan(plan)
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
            if not isinstance(v['size'],int) or v['size']!=z.getinfo(q).file_size:raise ValueError('size mismatch')
            t=stage/q;t.parent.mkdir(parents=True,exist_ok=True)
            with z.open(q) as src,t.open('xb') as dst:shutil.copyfileobj(src,dst,length=2**20)
            if digest(t)!=v['sha']:raise ValueError('artifact digest mismatch')
        # Every owner must have a real complete ordinary Lake trace.
        for m in plan['groups'][phase]:
            stem=source_path_for_module(m).with_suffix('').as_posix()
            if not all('project/lib/lean/'+stem+s in rows for s in ('.olean','.olean.hash','.trace')):
                raise ValueError('incomplete project bundle')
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
        expected.add(key);groups.setdefault((name,module),set()).add(relative)
    if expected!={q for q in rec['files'] if q.startswith('packages/')}:
        raise ValueError('extra package payload')
    if not all(pkg.module_bundle_complete(module,files) for (_,module),files in groups.items()):
        raise ValueError('incomplete package module bundle')
    count=pkg.restore_snapshot(ROOT,snapshot)
    if count!=len(receipt['files']):raise ValueError('incomplete locked package restore')
def main():
    p=argparse.ArgumentParser();p.add_argument('phase',choices=('common','left','right','assemble'))
    p.add_argument('paths',nargs='+',type=P);a=p.parse_args();ident=identity();resolve_packages()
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
        files=project_rows(plan['groups']['common'])
        modules=pkg.query_modules(ROOT,external+plan['groups']['common'])|{source_path_for_module(m).with_suffix('').as_posix() for m in external}
        print('Partition package closure candidates',len(modules),flush=True)
        snapshot=stage/'packages';count=pkg.save_snapshot(ROOT,snapshot,modules)
        if count==0:raise ValueError('no verified reusable package artifacts')
        print('Partition verified package artifact count',count,flush=True)
        files.update({'packages/'+q.relative_to(snapshot).as_posix():q for q in snapshot.rglob('*') if q.is_file()})
        packet(out,ident,'common',plan,files)
        try:read_packet(out,{**ident,'tree':'incorrect-source-control'},'common',stage/'negative')
        except ValueError as error:
            if str(error)!='cross-run/source/runtime receipt':raise
        else:raise AssertionError('real wrong-source receipt was admitted')
        print('Real producer packet wrong-source identity rejected',flush=True)
    elif a.phase in ('left','right'):
        incoming,out=a.paths;rec=read_packet(incoming,ident,'common',stage);plan=rec['plan']
        install_packages(stage,rec);install_projects(stage,rec)
        build(sorted(set(package_targets(plan))|set(plan['groups']['common'])),stock=True)
        build(ordered_modules(plan['groups'][a.phase],plan),label=a.phase+'-project',maximum_threads=2,limit=48);build(plan['groups'][a.phase],stock=True,label=a.phase)
        # A shared artifact may not be rebuilt or changed after validation.
        shared=project_rows(plan['groups']['common'])
        expected={q:v['sha'] for q,v in rec['files'].items() if q.startswith('project/')}
        if {q:digest(p) for q,p in shared.items()}!=expected:
            raise ValueError('common build output changed')
        packet(out,ident,a.phase,plan,project_rows(plan['groups'][a.phase]),digest(incoming))
    else:
        common,left,right=a.paths
        rec=read_packet(common,ident,'common',stage/'common');plan=rec['plan'];parts=[]
        for phase,path in [('left',left),('right',right)]:
            sr=stage/phase;part=read_packet(path,ident,phase,sr)
            if part['plan']!=plan or part['producer_sha']!=digest(common):raise ValueError('different dependency plan/producer')
            parts.append((sr,part))
        install_packages(stage/'common',rec);install_projects(stage/'common',rec)
        for sr,part in parts:install_projects(sr,part)
        build(sorted(set(package_targets(plan))|set(plan['groups']['common'])|set(plan['groups']['left'])|set(plan['groups']['right'])),stock=True)
        print('PARTITION SEED VERIFIED; ordinary full core verification must still run',flush=True)
    if identity()!=ident:raise ValueError('source runtime changed')
if __name__=='__main__':main()
