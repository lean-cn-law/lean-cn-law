"""Cross-runner qualification for one same-workflow experiment; not a cache."""
from pathlib import Path as P
import hashlib,json,os,platform,re,stat,subprocess as sp,sys,tempfile,time,zipfile
H=P(__file__).parent
repo=P(os.environ.get('GITHUB_WORKSPACE',os.getcwd()))
sha=lambda b:hashlib.sha256(b).hexdigest()
source={
'lean-toolchain':(repo/'lean-toolchain').read_bytes(),
'lakefile.toml':b'name = "Trial"\n[[lean_lib]]\nname = "Trial"\nglobs = ["Trial.+"]\n',
'Trial/Common.lean':b'def shared : Nat := 7\ntheorem shared_exact : shared = 7 := rfl\n',
'Trial/Left.lean':b'import Trial.Common\ndef left : Nat := shared + 1\ntheorem left_gate : left = 8 := rfl\n',
'Trial/Right.lean':b'import Trial.Common\ndef right : Nat := shared * 2\ntheorem right_gate : right = 14 := rfl\n',
'Trial/Join.lean':b'import Trial.Left\nimport Trial.Right\ntheorem join_gate : left + right = 22 := rfl\n'}
suffix={'lib/lean':('.olean','.olean.private','.olean.server','.ilean','.ir','.ir.sig','.trace'),'ir':('.c',)}
suffix={k:v+tuple(x+'.hash' for x in v if x!='.trace') for k,v in suffix.items()}
gates={'left':(b'import Trial.Left\nexample : left = 8 := left_gate\n',0),
       'right':(b'import Trial.Right\nexample : right = 14 := right_gate\n',0),
       'negative':(b'import Trial.Join\nexample : left + right = 99 := by decide\n',1)}
def allowed(module):
 return {f'.lake/build/{k}/Trial/{module}{x}' for k,v in suffix.items() for x in v}
def plain(root):
 for q,b in source.items():assert (root/q).read_bytes()==b
def new(root):
 root.mkdir()
 for q,b in source.items():
  f=root/q;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
def run(root,args,stdin=None,expected=0):
 plain(root);start=time.monotonic();p=sp.run(args,cwd=root,input=stdin,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=300,
       env=dict(os.environ,LEAN_NUM_THREADS='1'))
 elapsed=time.monotonic()-start;print('actual',root.name,args,p.returncode,round(elapsed,3),flush=True)
 print(p.stdout.decode('utf8','replace'),flush=True)
 assert (p.returncode==0 if expected==0 else p.returncode!=0),(args,p.returncode)
 return p.stdout,{'rc':p.returncode,'sha':sha(p.stdout),'seconds':elapsed}
def stock(root,*mods):
 return run(root,['lake','--no-build','--no-cache','build',*['+Trial.'+m+':olean' for m in mods]])
def build(root,*mods):
 return run(root,['lake','--no-cache','build',*['+Trial.'+m+':olean' for m in mods]])
def extract(root,m):
 plain(root);b={q:(root/q).read_bytes() for q in allowed(m) if (root/q).is_file()}
 assert any(x.endswith('.olean') for x in b) and any(x.endswith('.trace') for x in b)
 return b
def fingerprint(d):return {q:sha(b) for q,b in d.items()}
def runtime(root):
 prefix=P(sp.check_output(['lean','--print-prefix'],cwd=root).decode().strip())
 files=[prefix/'bin/lean',prefix/'bin/lake',prefix/'lib/lean/Init.olean']
 # Linux pinned native library bytes, not self-authored runtime metadata.
 files+=sorted((prefix/'lib').glob('libLean*'))+sorted((prefix/'lib/lean').glob('liblean*'))
 assert all(f.is_file() for f in files) and len(files)>=3
 return {'version':sp.check_output(['lean','--version'],cwd=root).decode().strip(),
         'files':{f.relative_to(prefix).as_posix():sha(f.read_bytes()) for f in files},
         'machine':platform.machine(),'runner_os':os.environ['RUNNER_OS'],
         'image_os':os.environ['ImageOS'],'image_version':os.environ['ImageVersion']}
def safe_identity(root):
 assert os.environ['GITHUB_EVENT_NAME']=='workflow_dispatch' and os.environ['GITHUB_REPOSITORY']=='lean-cn-law/lean-cn-law'
 assert os.environ['APPROVED_PARTITION_SHA']==os.environ['GITHUB_SHA']==sp.check_output(['git','rev-parse','HEAD'],cwd=repo).decode().strip()
 assert not sp.check_output(['git','diff','--name-only','HEAD','--','lean-toolchain','scripts/verification/partition_trial.py'],cwd=repo).strip()
 return {'repo':os.environ['GITHUB_REPOSITORY_ID'],'run':os.environ['GITHUB_RUN_ID'],'attempt':os.environ['GITHUB_RUN_ATTEMPT'],
         'commit':os.environ['GITHUB_SHA'],'source':fingerprint(source),'runtime':runtime(root)}
def packet(path,identity,phase,modules,extra):
 files={}
 for m,data in modules.items():
  assert set(data)<=allowed(m)
  files.update(data)
 rec={'identity':identity,'phase':phase,'modules':{m:fingerprint(v) for m,v in modules.items()},'extra':extra}
 with zipfile.ZipFile(path,'x',compression=zipfile.ZIP_DEFLATED) as z:
  z.writestr('receipt.json',json.dumps(rec,sort_keys=True))
  for q,b in files.items():z.writestr('files/'+q,b)
def read_packet(path,identity,phase,modules):
 with zipfile.ZipFile(path) as z:
  names=z.namelist();assert len(names)==len(set(names))
  info=z.infolist();assert all(not i.is_dir() and not stat.S_ISLNK(i.external_attr>>16) for i in info)
  assert sum(i.file_size for i in info)<16*2**20
  rec=json.loads(z.read('receipt.json'))
  assert rec['identity']==identity and rec['phase']==phase and set(rec['modules'])==set(modules)
  data={}
  for m,fp in rec['modules'].items():
   assert set(fp)<=allowed(m) and any(x.endswith('.olean') for x in fp) and any(x.endswith('.trace') for x in fp)
   for q,h in fp.items():
    b=z.read('files/'+q);assert sha(b)==h;data[q]=b
  assert set(names)=={'receipt.json'}|{'files/'+q for q in data}
 return rec,data
def install(root,data):
 plain(root)
 for q,b in data.items():
  f=root/q;assert not f.exists();f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
def same_gates(root,labels):
 return {k:run(root,['lake','env','lean','--stdin'],gates[k][0],gates[k][1])[1] for k in labels}
def cmp_gates(a,b):
 assert {k:(v['rc'],v['sha']) for k,v in a.items()}=={k:(v['rc'],v['sha']) for k,v in b.items()}
def standard(data):return {q:sha(b) for q,b in data.items() if q.endswith(('.olean','.ilean','.c'))}
def main():
 phase=sys.argv[1];args=[P(x).resolve() for x in sys.argv[2:]]
 base=P(tempfile.mkdtemp(prefix='partition-trial-'));r=base/'work';new(r);identity=safe_identity(r)
 if phase=='producer':
  out,=args;ordinary=base/'ordinary';new(ordinary);assert safe_identity(ordinary)==identity
  build(ordinary,'Join');stock(ordinary,'Join')
  baseline={m:standard(extract(ordinary,m)) for m in ('Common','Left','Right','Join')}
  baseline_gates=same_gates(ordinary,('left','right','negative'))
  build(r,'Common');stock(r,'Common')
  packet(out,identity,'producer',{'Common':extract(r,'Common')},{'baseline':baseline,'gates':baseline_gates})
 elif phase in ('left','right'):
  incoming,out=args;m=phase.capitalize()
  rec,data=read_packet(incoming,identity,'producer',['Common']);install(r,data);stock(r,'Common')
  log,_=build(r,m);assert not re.search(rb'\bBuilt Trial\.Common\b',log) and fingerprint(extract(r,'Common'))==rec['modules']['Common']
  stock(r,m);g=same_gates(r,(phase,));cmp_gates(g,{phase:rec['extra']['gates'][phase]})
  assert standard(extract(r,m))==rec['extra']['baseline'][m]
  packet(out,identity,phase,{m:extract(r,m)},{'shared':rec['modules']['Common'],'producer_sha':sha(incoming.read_bytes()),'gates':g})
 elif phase=='aggregate':
  common,left,right=args
  rec,data=read_packet(common,identity,'producer',['Common']);install(r,data)
  for side,path in [('left',left),('right',right)]:
   item,parts=read_packet(path,identity,side,[side.capitalize()])
   assert item['extra']['shared']==rec['modules']['Common'] and item['extra']['producer_sha']==sha(common.read_bytes())
   cmp_gates(item['extra']['gates'],{side:rec['extra']['gates'][side]});install(r,parts)
  stock(r,'Common','Left','Right')
  log,_=build(r,'Join');assert not re.search(rb'\bBuilt Trial\.(Common|Left|Right)\b',log)
  stock(r,'Join')
  cmp_gates(same_gates(r,('left','right','negative')),rec['extra']['gates'])
  assert all(standard(extract(r,m))==rec['extra']['baseline'][m] for m in ('Common','Left','Right','Join'))
  # Wrong source behind identical module name/imports: actual stock Lake
  # trace must refuse rather than trusting the artifact's own receipt.
  wrong=base/'wrong-source';new(wrong);install(wrong,data)
  f=wrong/'Trial/Common.lean';f.write_bytes(f.read_bytes().replace(b'7',b'8'))
  changed=sp.run(['lake','--no-build','--no-cache','build','+Trial.Common:olean'],
      cwd=wrong,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=300)
  print('wrong-source actual stock rc',changed.returncode,changed.stdout.decode('utf8','replace'))
  assert changed.returncode!=0
  # A separately damaged copy cannot authenticate its own receipt.
  corrupt=base/'corrupt.zip'
  with zipfile.ZipFile(common) as src,zipfile.ZipFile(corrupt,'x') as dst:
   names=src.namelist();target=next(n for n in names if n.startswith('files/'))
   for n in names:dst.writestr(n,src.read(n)+(b'bad' if n==target else b''))
  try:read_packet(corrupt,identity,'producer',['Common'])
  except AssertionError:pass
  else:raise AssertionError('corrupt artifact accepted')
  print('PASS official cross-runner qualification; no ordinary required gates changed')
 else:raise ValueError(phase)
if __name__=='__main__':main()
