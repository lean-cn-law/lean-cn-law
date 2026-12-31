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
