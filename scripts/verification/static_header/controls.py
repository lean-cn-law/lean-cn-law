import importlib.util,sys,tempfile,json,types,hashlib
from pathlib import Path
if sys.platform=='win32':
    sys.modules.setdefault('fcntl',types.ModuleType('fcntl'))
modspec=importlib.util.spec_from_file_location('shim',Path(__file__).with_name('compiler.py'))
m=importlib.util.module_from_spec(modspec);modspec.loader.exec_module(m)
with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as tmp:
    t=Path(tmp).resolve();m.root=t
    p=t/'OtherLaw'/'Fresh.lean';p.parent.mkdir();p.write_text('fixture')
    setup=t/'setup.json'
    sys.path.insert(0,str(Path.cwd()/'scripts'))
    header=lambda tag: {'imports':[tag],'headerBytes':len(p.read_bytes()),'rawSHA':hashlib.sha256(p.read_bytes()).hexdigest()}
    m.policy={'headers':{str(p):header('A')},'lean_sha':'T','job':'J','sources':{str(p):m.h(p)}}
    args=[str(p)]
    for flag,ext in [('-o','.olean'),('-i','.ilean'),('-c','.c'),('-b','.bc')]:args.extend([flag,str(t/'.lake/build'/('Fresh'+ext))])
    m.args=args+['--setup',str(setup),'--json']
    def ctx(**opts):
        setup.write_text(json.dumps(dict({'name':'OtherLaw.Fresh','isModule':False,'importArts':{},'dynlibs':[],'plugins':[],'options':{}},**opts)))
        return m.context()
    before=ctx()
    assert before and len(before[3])==4
    for v in [dict(plugins=['x']),dict(isModule=True),dict(name='Another.Wrong'),dict(imports=['Unexpected'])]:assert ctx(**v) is None
    for v in [dict(importArts={'foo':['a']}),dict(options={'a':True}),dict(package='abc')]:assert ctx(**v)[4]!=before[4]
    m.policy['headers'][str(p)]=header('B');assert ctx()[4]!=before[4]
    m.policy['headers'][str(p)]=header('A');m.policy['job']='J2';assert ctx()[4]!=before[4]
    m.policy['job']='J';m.args=['--incr-load=x']+m.args;assert ctx() is None
    m.args=m.args[1:];p.write_text('changed');assert ctx() is None
    p.write_text('fixture');assert ctx()==before
    p.write_text('\nfixture');m.policy['sources'][str(p)]=m.h(p);assert ctx() is None
    p.write_text('fixture');m.policy['sources'][str(p)]=m.h(p);assert ctx()==before

    m.key='x';m.snap=t/'snapshot';m.dep=t/'snapshot.deps';imp=t/'A.olean'
    if sys.platform=='win32':
        m.clean=lambda f:f.is_file() and not f.is_symlink() # POSIX uid gate tested only in CI
    for f in [m.snap,m.dep,imp]:f.write_bytes(b'test')
    seal=dict(job='J',key='x',files={str(f):m.bind(f) for f in [m.snap,m.dep]},imports={str(imp):m.bind(imp)})
    assert m.verify_header(seal)==seal
    def reject(r):
        try:m.verify_header(r)
        except RuntimeError:return
        raise AssertionError('stale snapshot accepted')
    events=[]
    def unlock():
        events.append('unlock')
    warm=dict(seal,testedNames=['A','B'])
    assert not m.reader_trial(False,warm,unlock) and events==['unlock']
    assert m.reader_trial(True,warm,unlock)
    assert m.reader_trial(False,dict(seal,testedNames=['A']),unlock)
    assert m.reader_trial(False,None,unlock)
    assert events==['unlock']
    reject(dict(seal,job='K'));reject(dict(seal,key='y'))
    for f in [m.snap,m.dep,imp]:
        f.write_bytes(b'mutated')
        reject(seal)
        f.write_bytes(b'test')
        seal['imports' if f==imp else 'files'][str(f)]=m.bind(f)
        assert m.verify_header(seal)==seal
print('12 context checks + 5 stale seal rejects and recovery passed, no Lean invocation')

# Actual decision used by the adapter: repeated first names cannot enable warm-only.
assert m.trial_needed(True,False,{'testedNames':['A','B']})
assert m.trial_needed(False,True,None)
assert m.trial_needed(False,False,{'testedNames':['A']})
assert not m.trial_needed(False,False,{'testedNames':['A','B']})
for names in (None, ['A','A'], ['A',None], ['A','']):
    try: m.trial_needed(False,False,{'testedNames':names})
    except RuntimeError: pass
    else: raise AssertionError('invalid cross-file receipt accepted')
print('8 cross-file group proof controls passed, no Lean invocation')

# Discovery stays with Lean. The streaming prefilter must preserve exact
# full-file hashes and candidates, including a hit crossing a read boundary.
spec=importlib.util.spec_from_file_location('job',Path(__file__).with_name('job.py'))
j=importlib.util.module_from_spec(spec);spec.loader.exec_module(j)
with tempfile.TemporaryDirectory() as folder:
    j.root=Path(folder).resolve()
    source=j.root/'Example.lean'
    marker=b'formalized_article'
    for offset in range(len(marker)+1):
        raw=b'x'*(65536-offset)+marker+b'tail'
        source.write_bytes(raw)
        candidates=[]
        assert j.scan_source(source,candidates)==j.h(source) and candidates==[source]
    source.write_bytes(marker[:-1])
    candidates=[]
    assert j.scan_source(source,candidates)==j.h(source) and not candidates
    source.write_bytes('··'.encode()+marker)
    files={str(source):j.h(source)}
    row=dict(path=source.name,imports=['A'],headerBytes=4)
    assert j.headers_for([row],files)[str(source)]['rawSHA']==hashlib.sha256('··'.encode()).hexdigest()
    for size in [0,True,-1,999]:
        try:j.headers_for([dict(row,headerBytes=size)],files)
        except RuntimeError:pass
        else:raise AssertionError('invalid extent accepted')
    source.write_bytes('··'.encode()+marker+b'!')
    try:j.headers_for([row],files)
    except RuntimeError:pass
    else:raise AssertionError('body drift accepted')
print('Streaming offsets, partial marker, UTF-8, invalid extents and source drift passed')
with tempfile.TemporaryDirectory() as folder:
    j.root=Path(folder).resolve()
    prefix=b'actual import bytes'
    raws=[prefix+b'\n',prefix+b'\n\n',prefix+b' /- different doc -/\n',b'other import bytes\n']
    chosen=[];files={}
    for i,raw in enumerate(raws):
        source=j.root/f'Case{i}.lean';source.write_bytes(raw+b'body')
        files[str(source)]=j.h(source)
        chosen.append(dict(path=source.name,imports=['A'] if i<3 else ['B'],
                           headerBytes=len(raw),reuseBytes=len(prefix)))
    receipts=j.headers_for(chosen,files)
    keys=[m.header_reuse_key(receipts[str(j.root/row['path'])]) for row in chosen]
    assert keys[0]==keys[1] and keys[0]!=keys[2] and keys[0]!=keys[3]
    assert len(j.grouped(chosen,receipts,resident=True))==3
    assert len(j.grouped(chosen,receipts))==4
    # The production default remains exact, even though the detector
    # now supplies a candidate trimmed extent.
    assert m.full_header_key(receipts[str(j.root/chosen[0]['path'])]) != m.full_header_key(receipts[str(j.root/chosen[1]['path'])])
    first=receipts[str(j.root/chosen[0]['path'])]
    assert m.verified_header_reuse(raws[0]+b'body',first)==keys[0]
    assert m.verified_header_reuse(raws[1]+b'body',first)==keys[0]  # body is separately source-sealed
    assert m.verified_header_reuse(prefix+b'X'+b'body',first) is None
    malformed=dict(first,reuseBytes=0)
    try:m.header_reuse_key(malformed)
    except RuntimeError:pass
    else:raise AssertionError('invalid trimmed extent accepted')
    # A malicious receipt cannot hide comment bytes from the reuse digest.
    doc=dict(receipts[str(j.root/chosen[2]['path'])],reuseBytes=len(prefix),
             reuseSHA=hashlib.sha256(prefix).hexdigest())
    assert m.verified_header_reuse(raws[2]+b'body',doc) is None
print('Native reported tail whitespace grouping, raw seal and differing doc/import controls passed')


# The actual detector's installation and executable must agree. Reject
# malformed, wrong-runtime, non-executable, and changed binary receipts
# before any ordinary or resident compiler can be launched.
if sys.platform!='win32':
    with tempfile.TemporaryDirectory() as folder:
        private=Path(folder).resolve();prefix=private/'toolchain';lean=prefix/'bin/lean'
        lean.parent.mkdir(parents=True);lean.write_bytes(b'pinned compiler');lean.chmod(0o700)
        other=private/'other';other.write_bytes(b'wrong compiler');other.chmod(0o700)
        receipt=private/'compiler.json';valid=dict(prefix=str(prefix),executable=str(lean))
        receipt.write_text(json.dumps(valid))
        compiler=j.discovered_compiler(private)
        assert compiler==dict(path=str(lean),sha=j.h(lean)) and j.checked_discovered_compiler(compiler)==lean
        for wrong in ({},dict(valid,extra='unexpected'),dict(valid,prefix='relative'),
                      dict(valid,executable=str(other)),dict(valid,prefix=str(other))):
            receipt.write_text(json.dumps(wrong))
            try:j.discovered_compiler(private)
            except (RuntimeError,OSError):pass
            else:raise AssertionError('invalid detector compiler receipt accepted')
        receipt.write_text(json.dumps(valid));lean.chmod(0o600)
        try:j.discovered_compiler(private)
        except RuntimeError:pass
        else:raise AssertionError('nonexecutable detector compiler accepted')
        lean.chmod(0o700);lean.write_bytes(b'compiler drift')
        try:j.checked_discovered_compiler(compiler)
        except RuntimeError:pass
        else:raise AssertionError('changed detector compiler accepted')
    print('Detected compiler identity, actual file seal and changed runtime controls passed')

# Resident admission uses exactly the same actual compiler context. Test the
# pinned classic/module import-region shapes and independent output containment.
if sys.platform != 'win32':
    import resident_broker as resident
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp).resolve();source=root/'Trial/A.lean';source.parent.mkdir();source.write_text('fixture')
        build=root/'.lake/build';lib=build/'lib/lean/Trial';ir=build/'ir/Trial';lib.mkdir(parents=True);ir.mkdir(parents=True)
        setup=ir/'A.setup.json';artifact=lib/'Dep.olean';artifact.write_bytes(b'ordinary');signature=ir/'Dep.ir.sig';signature.write_bytes(b'ir')
        def setup_for(values):setup.write_text(json.dumps(dict(importArts=values,dynlibs=[])))
        setup_for({'Dep':[[str(artifact)]]});assert resident.imports(setup,[build])=={artifact}
        setup_for({'Dep':[[str(artifact)],[str(signature)]]});assert resident.imports(setup,[build])=={artifact,signature}
        outside=root/'outside.olean';outside.write_bytes(b'bad')
        for val in ([str(artifact)],[],[[]],[[str(artifact)],[],[]],[[str(outside)]]):
            setup_for({'Dep':val})
            try:resident.imports(setup,[build])
            except RuntimeError:pass
            else:raise AssertionError('invalid resident region accepted')
        setup_for({'Dep':[[str(artifact)]]})
        outputs={'-o':lib/'A.olean','-i':lib/'A.ilean','-c':ir/'A.c'}
        assert resident.outputs_for(root,source,setup,outputs)
        assert not resident.outputs_for(root,source,setup,dict(outputs,**{'-o':lib/'Wrong.olean'}))
        assert not resident.outputs_for(root,source,setup,dict(outputs,**{'-b':ir/'A.bc'}))
        assert not resident.outputs_for(root,source,ir/'Wrong.setup.json',outputs)
        outputs['-o'].write_bytes(b'old');assert not resident.outputs_for(root,source,setup,outputs)
    print('Resident strict classic/module regions and output containment controls passed')

# Generic cold target/receipt contract (no Lean invocation): the original
# roster is retained, unrecognized targets remain ordinary, and no forged
# resident result or synthetic/corrupted actual Lake trace is accepted.
with tempfile.TemporaryDirectory() as folder:
    j.root=Path(folder).resolve()
    paths=['Independent/A.lean','Independent/B.lean','Independent/C.lean']
    chosen=[dict(path=paths[1]),dict(path=paths[0])]
    assert j.cold_order(paths,chosen)==[paths[1],paths[0],paths[2]]
    for bad in ([dict(path=paths[0])]*2,[dict(path='Other/Wrong.lean')]):
        try:j.cold_order(paths,bad)
        except RuntimeError:pass
        else:raise AssertionError('invalid cold partition accepted')
    inputs={};artifacts={};traces=[]
    for p in paths:
        f=j.root/p;f.parent.mkdir(parents=True,exist_ok=True);f.write_text('fixture');inputs[str(f)]=j.h(f)
        stem=Path(p).with_suffix('');trace=j.root/'.lake/build/lib/lean'/stem.with_suffix('.trace');trace.parent.mkdir(parents=True,exist_ok=True);trace.write_text(json.dumps(dict(synthetic=False,outputs={'o':['stock']})));traces.append(trace)
        for flag,tree,suffix in [('-o','lib/lean','.olean'),('-i','lib/lean','.ilean'),('-c','ir','.c')]:
            f=j.root/'.lake/build'/tree/stem.with_suffix(suffix);f.parent.mkdir(parents=True,exist_ok=True);f.write_text('ordinary bytes');artifacts.setdefault(p,{})[flag]={'sha':j.h(f),'bytes':f.stat().st_size}
    op=dict(label='resident',seconds=1,artifacts=artifacts[paths[0]],stdout='out',stderr='err')
    stem=Path(paths[0]).with_suffix('');setup=j.root/'.lake/build/ir'/stem.with_suffix('.setup.json');setup.write_text('actual setup');argv=[str(j.root/paths[0])]
    for flag,tree,suffix in [('-o','lib/lean','.olean'),('-i','lib/lean','.ilean'),('-c','ir','.c')]:argv.extend([flag,str(j.root/'.lake/build'/tree/stem.with_suffix(suffix))])
    argv.extend(['--setup',str(setup),'--json'])
    record=dict(module='Independent.A',source=inputs[str(j.root/paths[0])],setup=dict(sha=j.h(setup)),argv=argv,adapterSeconds=dict(context=1,queue=1,beforeLoad=1,afterLoad=1,outputs=1,other=1),phaseNs=[1,1,1,1],contextSeconds=dict(resolve=1,region_prepare=1,other=1),records=[dict(op,label='ordinary'),op])
    result=j.cold_receipts(paths,chosen,inputs,[record]);assert (result['requested'],result['eligible'],result['resident'],result['ordinary_fallback'],result['ordinary_comparisons'])==(3,2,1,2,1)
    for bad in ([dict(record,module='Other.Wrong')],[record,record],[dict(record,source='wrong')],[dict(record,setup={'sha':'wrong'})],[dict(record,records=[dict(op,label='ordinary',stdout='forged'),op])]):
        try:j.cold_receipts(paths,chosen,inputs,bad)
        except RuntimeError:pass
        else:raise AssertionError('forged resident receipt accepted')
    traces[2].write_text(json.dumps(dict(synthetic=True,outputs={'o':['stock']})))
    try:j.cold_receipts(paths,chosen,inputs,[record])
    except RuntimeError:pass
    else:raise AssertionError('synthetic ordinary fallback trace accepted')
print('Cold exact roster, actual output/diagnostic identity and ordinary fallback trace controls passed')

# Exact relay transport and measured admission math. These are engineering
# controls, not Lean proofs or a substitute for the real native Lake smoke.
if sys.platform != 'win32':
    import io,struct
    def segment(s):
        b=s.encode();return struct.pack('!I',len(b))+b
    raw=b'CRS1'+struct.pack('!I',2)+segment('OtherLaw/«12-条»')+segment('-Dfoo=1')+segment('/actual/path')+segment('/pinned/lean')
    assert resident.read_request(io.BytesIO(raw))==dict(argv=['OtherLaw/«12-条»','-Dfoo=1'],leanPath='/actual/path',lean='/pinned/lean')
    for malformed in (b'WRNG'+raw[4:],raw[:-1],b'CRS1'+struct.pack('!I',4097),b'CRS1'+struct.pack('!I',1)+segment('bad\0name')+segment('/path')+segment('/lean')):
        try:resident.read_request(io.BytesIO(malformed))
        except (RuntimeError,UnicodeError):pass
        else:raise AssertionError('malformed relay frame accepted')
    assert resident.response(resident.wire(23,b'out\0',b'err\xff'))==struct.pack('!III',23,4,4)+b'out\0err\xff'
    assert resident.response(dict(ordinaryFallback=True))==struct.pack('!III',256,0,0)
    G=1024**3
    assert resident.admitted_slots(3,15*G,0,0,[])[0]==2
    assert resident.admitted_slots(3,14*G,2*G,2,[])[0]==2
    assert resident.admitted_slots(3,12*G,2*G,2,[800*1024**2,850*1024**2])[0]==3
    assert resident.admitted_slots(3,4*G+100,2*G,2,[800*1024**2])[0]==2
    assert resident.admitted_slots(3,12*G,4*G+900*1024**2,2,[800*1024**2])[0]==2
    assert resident.admitted_slots(3,12*G,2*G,2,[3*G])[0]==2
    print('Binary relay transport and bounded measured admission controls passed')

# Demand-aware worker leases are bounded by exact reviewed raw-header roster
# only as an upper bound. Actual setup keys must still match. These are
# scheduling controls with no Lean invocation or substitute proof result.
if sys.platform != 'win32':
    import collections,threading,time
    from concurrent.futures import ThreadPoolExecutor
    from unittest.mock import patch
    class FakeWorker:
        def __init__(self,broker,key,path,lean_path,cohort):
            self.key=key;self.path=path;self.cohort=cohort;self.count=0;self.assigned=0;self.tested=set();self.busy=True;self.closed=False
        def close(self):assert not self.closed;self.closed=True
    def fixture_broker(root,sizes,limit=3):
        b=resident.Broker.__new__(resident.Broker);b.cv=threading.Condition();b.failed=None;b.workers=[];b.serial=0;b.job=root;b.admitted=limit;b.reserve=2*1024**3;b.cohort_sizes=collections.Counter(sizes);b.cohort_assigned=collections.Counter();b.retirements=[];b.capacity_waits=0;return b
    def run_request(b,cohort,key,index):
        w=b.acquire(key,'/actual/path',cohort);assert w.key==key and w.cohort==cohort and 1<=w.assigned<=resident.BOUND
        # Real concurrent reservations/release; the work here is intentionally
        # synthetic, not a formal compiler timing or proof comparison.
        time.sleep(.001 if index%3 else .002)
        with b.cv:w.count+=1
        b.release(w)
    with tempfile.TemporaryDirectory() as folder, patch.object(resident,'Worker',FakeWorker), patch.object(resident,'available_bytes',return_value=16*1024**3):
        root=Path(folder);b=fixture_broker(root,{'B':56,'N':100})
        with ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(lambda i:run_request(b,'B','actual-B',i),range(56)))
        assert b.serial==2,b.serial
        with ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(lambda i:run_request(b,'N','actual-N',i),range(100)))
        for w in list(b.workers):b.retire(w,'complete')
        assert b.serial==6 and b.cohort_assigned=={'B':56,'N':100},(b.serial,b.cohort_assigned)
        assert sum(w['requests'] for w in b.retirements)==156 and all(w['requests']<=32 for w in b.retirements)
        assert b.capacity_waits>0
        try:b.acquire('actual-B','/actual/path','B')
        except RuntimeError:pass
        else:raise AssertionError('extra unreviewed cohort capacity accepted')
        # The same raw header can split into different actual compiler keys;
        # a one-worker lane may need a real eviction, never cross-key reuse.
        b=fixture_broker(root,{'mixed':3},limit=1)
        for i,key in enumerate(['actual-A','actual-B','actual-A']):run_request(b,'mixed',key,i)
        for w in list(b.workers):b.retire(w,'complete')
        assert b.serial==3 and [x['reason'] for x in b.retirements]==['different-key','different-key','complete']
    print('Demand-aware bounded reservations: 56+100 -> 6 synthetic workers, actual-key split and extra-request rejection passed')

    # Immutable import-plan cache: exact same actual descriptor may reuse
    # canonical path validation, never a changed file or a linked ancestor.
    with tempfile.TemporaryDirectory() as folder:
        root=Path(folder).resolve();parent=root/'package'/'lib';parent.mkdir(parents=True);p=parent/'A.olean';p.write_bytes(b'actual region');q=parent/'A.ir.sig';q.write_bytes(b'actual IR')
        desc=dict(importArts={'A':[[str(p)]]},dynlibs=[]);ledger=resident.RegionLedger([root])
        plan=ledger.prepare(desc);assert ledger.prepare(desc)==plan and ledger.metrics['descriptor_hits']==1 and ledger.metrics['initial_region_hashes']==1
        changed=dict(importArts={'A':[[str(p)],[str(q)]]},dynlibs=[]);other=ledger.prepare(changed);assert other!=plan and ledger.metrics['descriptor_misses']==2 and ledger.metrics['initial_region_hashes']==2
        ledger.finish();assert ledger.metrics['final_region_hashes']==2
        old=parent/'saved';p.rename(old);p.symlink_to(old)
        try:ledger.prepare(desc)
        except RuntimeError:pass
        else:raise AssertionError('same-content symlink region accepted')
        p.unlink();old.rename(p)
        ledger=resident.RegionLedger([root]);plan=ledger.prepare(desc);move=root/'moved-lib';parent.rename(move);parent.symlink_to(move,target_is_directory=True)
        try:ledger.authenticate(plan)
        except RuntimeError:pass
        else:raise AssertionError('same-content symlink ancestor accepted')
        parent.unlink();move.rename(parent)
        ledger=resident.RegionLedger([root]);plan=ledger.prepare(desc);p.write_bytes(b'changed bytes')
        for action in (lambda:ledger.authenticate(plan),ledger.finish):
            try:action()
            except RuntimeError:pass
            else:raise AssertionError('changed exact region accepted')
    print('Exact shared import descriptor, file/ancestor replacement and final digest controls passed')

    # Setup bytes captured with the actual key: two identical setup plans
    # differing only in the real module name can share a validation plan;
    # an identically shaped setup at a wrong output path cannot accelerate.
    with tempfile.TemporaryDirectory() as folder:
        root=Path(folder).resolve();policy={'sources':{},'headers':{},'lean_sha':'T','job':'J'};entries=[]
        for n in ['A','B']:
            source=root/f'Independent/{n}.lean';source.parent.mkdir(parents=True,exist_ok=True);raw=b'fixture';source.write_bytes(raw);sha=hashlib.sha256(raw).hexdigest();policy['sources'][str(source)]=sha;policy['headers'][str(source)]={'imports':[],'rawSHA':sha,'headerBytes':len(raw)}
            lib=root/'.lake/build/lib/lean/Independent';ir=root/'.lake/build/ir/Independent';lib.mkdir(parents=True,exist_ok=True);ir.mkdir(parents=True,exist_ok=True);setup=ir/f'{n}.setup.json';setup.write_text(json.dumps(dict(name='Independent.'+n,isModule=False,importArts={},dynlibs=[],plugins=[],options={})))
            args=[str(source),'-o',str(lib/f'{n}.olean'),'-i',str(lib/f'{n}.ilean'),'-c',str(ir/f'{n}.c'),'--setup',str(setup),'--json'];captured={};entry=m.resolve_context(args,policy,root,'/actual/path',captured);assert entry and captured['setup']==m.bind(setup) and captured['source']==sha;entries.append((entry,captured))
            wrong=root/f'{n}.setup.json';wrong.write_bytes(setup.read_bytes());args[-2]=str(wrong);bad={};assert m.resolve_context(args,policy,root,'/actual/path',bad) is None and not bad
        assert entries[0][0][4]==entries[1][0][4] and entries[0][1]['descriptor']==entries[1][1]['descriptor'] and entries[0][1]['setup']!=entries[1][1]['setup']
    print('Single authenticated actual setup bytes and wrong setup path controls passed')


# Timing-only profile preserves original authenticated records and exact cohorts.
def fixture_profile(name,phase,trial):
    return dict(module=name,phaseNs=[phase,2,3,4],
        records=([dict(label="ordinary")] if trial else [])+
        [dict(label="resident",artifacts={"-o":{"bytes":123},"-i":{"bytes":4},"-c":{"bytes":42}})])
rows=[fixture_profile("A",100,True),fixture_profile("B",300,True),
      *[fixture_profile(str(i),i,False) for i in range(1,21)]]
profile=j.native_phase_profile(rows)
assert profile["ordinary_compared"]["count"]==2 and profile["resident_only"]["count"]==20
p=profile["ordinary_compared"]["phases"]["frontend"]
assert p["sum_seconds"]==400/1e9 and p["median_seconds"]==100/1e9 and p["p95_seconds"]==300/1e9
assert p["slowest"][0]=={"module":"B","seconds":300/1e9,"artifact_bytes":{"-o":123,"-i":4,"-c":42}}
p=profile["resident_only"]["phases"]["frontend"]
assert p["p95_seconds"]==19/1e9 and len(p["slowest"])==5
assert j.native_phase_profile([])["resident_only"]["phases"]["c"]["p95_seconds"] is None
for invalid in ([1,2,3],[-1,2,3,4],[True,2,3,4],[1.0,2,3,4]):
    try:j.native_phase_profile([dict(rows[0],phaseNs=invalid)])
    except RuntimeError:pass
    else:raise AssertionError("invalid native timing receipt accepted")
print("Actual native timing receipt distribution, top-5, empty and malformed controls passed")

# Authenticated shared source seal pure controls; no Lean/Lake invocations.
"""Unit-only synthetic receipt controls; does not run Lean or claim measured speed."""
from pathlib import Path
import copy, json, subprocess, tempfile, unittest
from source_seal import *

class SourceSealTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(); self.root=Path(self.tmp.name).resolve()
        git(self.root,"init","-q"); git(self.root,"config","user.name","unit"); git(self.root,"config","user.email","unit@example.invalid")
        self.requested=["LawA/Article.lean"]
        names=[*CONTROL_ROOTS,"LawA.Article","Common.Shared","LawB.Unrelated"]
        def write(rel,value):
            p=self.root/rel; p.parent.mkdir(parents=True,exist_ok=True);p.write_text(value)
        self.write=write
        write(".gitignore",".lake/\n")
        for name in names:write(source_path_for_module(name),"Genuine test source "+name+"\n")
        for rel in (*CONFIG,*ADAPTERS):
            write(rel,json.dumps({"packagesDir":".lake/packages","packages":[]}) if rel=="lake-manifest.json" else "unit config\n")
        git(self.root,"add",".");git(self.root,"commit","-qm","one")
        self.candidate=git(self.root,"rev-parse","HEAD").decode().strip()
        def row(name):
            rel=source_path_for_module(name)
            return dict(name=name, packageRoot=str(self.root), source=str(self.root/rel),
                        olean=str(self.root/".lake/build/lib/lean"/rel.with_suffix(".olean")))
        self.receipt=dict(candidate=self.candidate,
            roots={**{k:[] for k in CONTROL_ROOTS},"LawA.Article":["Common.Shared"]},
            modules=[row(k) for k in (*CONTROL_ROOTS,"LawA.Article","Common.Shared")])
    def tearDown(self):self.tmp.cleanup()
    def verify(self, receipt=None, candidate=None):
        return verify_plan(self.root,candidate or self.candidate,self.requested,receipt or self.receipt)
    def valid_setup(self):
        return dict(importArts={"Common.Shared":[[str(self.root/".lake/build/lib/lean/Common/Shared.olean")]]},dynlibs=[])
    def test_only_actual_law_shared_closure_bytes(self):
        plan=self.verify();self.assertIn(str(self.root/"Common/Shared.lean"),plan["sources"])
        self.assertNotIn(str(self.root/"LawB/Unrelated.lean"),plan["sources"])
        self.assertTrue(check_native_setup(plan,"LawA.Article",self.valid_setup()))
        self.assertTrue(recheck(self.root,self.candidate,self.requested,self.receipt,plan))
    def test_unknown_or_missing_importer_fails(self):
        r=copy.deepcopy(self.receipt);r["modules"].pop()
        with self.assertRaisesRegex(ValueError,"missing Lake importer"): self.verify(r)
        with self.assertRaisesRegex(ValueError,"setup imports differ"):check_native_setup(self.verify(),"LawA.Article",dict(importArts={},dynlibs=[]))
        s=self.valid_setup();s["importArts"]["LawB.Unrelated"]=[["not actual"]]
        with self.assertRaisesRegex(ValueError,"setup imports differ"):check_native_setup(self.verify(),"LawA.Article",s)
    def test_same_module_wrong_actual_artifact_rejected(self):
        s=self.valid_setup();s["importArts"]["Common.Shared"][0][0]+=".fake"
        with self.assertRaisesRegex(ValueError,"artifact path differs"): check_native_setup(self.verify(),"LawA.Article",s)
    def test_dirty_shared_or_unrelated_rejected(self):
        for rel in ("Common/Shared.lean","LawB/Unrelated.lean"):
            old=(self.root/rel).read_text();self.write(rel,old+"changed")
            with self.assertRaisesRegex(ValueError,"dirty"):self.verify()
            self.write(rel,old)
    def test_untracked_source_rejected(self):
        self.write("LawB/New.lean","unexpected")
        with self.assertRaisesRegex(ValueError,"untracked"):self.verify()
    def test_hidden_index_flag_rejected(self):
        git(self.root,"update-index","--assume-unchanged","LawB/Unrelated.lean")
        with self.assertRaisesRegex(ValueError,"assume-unchanged"):self.verify()
    def test_new_unrelated_approved_snapshot_stable_local_sources(self):
        old=self.verify()
        self.write("LawB/Unrelated.lean","different committed source")
        git(self.root,"add","LawB/Unrelated.lean");git(self.root,"commit","-qm","two")
        new=git(self.root,"rev-parse","HEAD").decode().strip()
        with self.assertRaisesRegex(ValueError,"candidate HEAD mismatch"):self.verify()
        r=copy.deepcopy(self.receipt);r["candidate"]=new
        checked=self.verify(r,new)
        self.assertEqual(old["sources"],checked["sources"])
        self.assertNotEqual(old["candidate"],checked["candidate"])
    def test_locked_package_exact_source_and_dirty_rejection(self):
        package=self.root/".lake/packages/pkg";package.mkdir(parents=True)
        git(package,"init","-q");git(package,"config","user.name","unit")
        git(package,"config","user.email","unit@example.invalid")
        src=package/"Pkg/Shared.lean";src.parent.mkdir();src.write_text("package source\n")
        git(package,"add",".");git(package,"commit","-qm","pinned")
        rev=git(package,"rev-parse","HEAD").decode().strip()
        self.write("lake-manifest.json", json.dumps({"packagesDir":".lake/packages","packages":[
            {"type":"git","name":"pkg","rev":rev,"subDir":None}]}))
        git(self.root,"add","lake-manifest.json");git(self.root,"commit","-qm","package lock")
        head=git(self.root,"rev-parse","HEAD").decode().strip()
        r=copy.deepcopy(self.receipt);r["candidate"]=head
        r["roots"]["LawA.Article"].append("Pkg.Shared")
        r["modules"].append(dict(name="Pkg.Shared",packageRoot=str(package),source=str(src),
            olean=str(package/".lake/build/lib/lean/Pkg/Shared.olean")))
        self.assertIn(str(src),self.verify(r,head)["sources"])
        broken=copy.deepcopy(r);broken["modules"][-1]["packageRoot"]=str(self.root)
        with self.assertRaisesRegex(ValueError,"source layout"):self.verify(broken,head)
        src.write_text("dirty package source\n")
        with self.assertRaisesRegex(ValueError,"unverified locked package"):self.verify(r,head)
    def test_every_actual_closure_source_matches_initial_full_seal(self):
        plan=self.verify()
        whole={str(self.root/name):hashlib.sha256((self.root/name).read_bytes()).hexdigest()
               for name in root_snapshot(self.root,self.candidate)}
        shared=dict(candidate=self.candidate,requested=self.requested,sources=whole)
        self.assertEqual(verify_shared_scope(self.root,shared,self.receipt),plan)
        shared["sources"][str(self.root/"Common/Shared.lean")]="0"*64
        with self.assertRaisesRegex(ValueError,"whole-job source seal"):verify_shared_scope(self.root,shared,self.receipt)
    def test_whole_job_shared_context_starts_and_finishes_once(self):
        from unittest.mock import patch
        import job
        context=dict(candidate=self.candidate)
        whole={str(self.root/name):hashlib.sha256((self.root/name).read_bytes()).hexdigest()
               for name in root_snapshot(self.root,self.candidate)}
        with patch.object(job,"root",self.root), patch.object(job,"trusted_trial_context",return_value=context), patch.object(job,"manifest",return_value=whole) as manifest:
            with job.shared_source_seal(approval="APPROVED_HISTORY_SHA") as scope:
                for name in self.requested:
                    scope.verify_active("APPROVED_HISTORY_SHA")
                    self.assertEqual(scope.sources_for([name])["sources"],whole)
                    scope.register(dict(module=name))
                self.assertEqual(manifest.call_count,1)
            self.assertEqual(manifest.call_count,2)
            with self.assertRaisesRegex(RuntimeError,"no longer matches"):scope.verify_active("APPROVED_HISTORY_SHA")
        with patch.object(job,"root",self.root), patch.object(job,"trusted_trial_context",return_value=context), patch.object(job,"manifest",side_effect=[whole,dict(whole,changed="x")]):
            with self.assertRaisesRegex(RuntimeError,"changed before job completion"):
                with job.shared_source_seal(approval="APPROVED_HISTORY_SHA"):
                    pass
    def test_wrong_actual_root(self):
        r=copy.deepcopy(self.receipt);r["roots"].pop("LawA.Article")
        with self.assertRaisesRegex(ValueError,"root closure"):self.verify(r)


_suite=unittest.defaultTestLoader.loadTestsFromTestCase(SourceSealTests)
assert unittest.TextTestRunner(verbosity=1).run(_suite).wasSuccessful()
