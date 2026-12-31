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
            f=j.root/'.lake/build'/tree/stem.with_suffix(suffix);f.parent.mkdir(parents=True,exist_ok=True);f.write_text('ordinary bytes');artifacts.setdefault(p,{})[flag]={'sha':j.h(f)}
    op=dict(label='resident',seconds=1,artifacts=artifacts[paths[0]],stdout='out',stderr='err')
    stem=Path(paths[0]).with_suffix('');setup=j.root/'.lake/build/ir'/stem.with_suffix('.setup.json');setup.write_text('actual setup');argv=[str(j.root/paths[0])]
    for flag,tree,suffix in [('-o','lib/lean','.olean'),('-i','lib/lean','.ilean'),('-c','ir','.c')]:argv.extend([flag,str(j.root/'.lake/build'/tree/stem.with_suffix(suffix))])
    argv.extend(['--setup',str(setup),'--json'])
    record=dict(module='Independent.A',source=inputs[str(j.root/paths[0])],setup=dict(sha=j.h(setup)),argv=argv,adapterSeconds=dict(context=1,queue=1,beforeLoad=1,afterLoad=1,outputs=1,other=1),phaseNs=[1,1,1,1],records=[dict(op,label='ordinary'),op])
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
