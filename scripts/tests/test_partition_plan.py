from pathlib import Path as P
import unittest
import copy, json, tempfile
from scripts.verification import partition_plan as p, partition_wait as wait, partition_trial as trial
class PartitionTests(unittest.TestCase):
 def test_diamond_and_exact_coverage(self):
  graph={'Common':set(),'Left':{'Common'},'Right':{'Common'},'CnLaw':{'Left','Right'},'Main':{'CnLaw'}}
  targets=set(graph);w={k:1 for k in graph}
  result=p.split_graph(targets,graph,w,{'CnLaw','Main'})
  self.assertEqual(result['common'],['Common'])
  self.assertEqual({tuple(result['left']),tuple(result['right'])},{('Left',),('Right',)})
  p.verify_partition(targets,graph,result)
  for changed in [dict(result,left=[]),dict(result,left=['Left','Right'],right=['Right'])]:
   with self.assertRaises(ValueError):p.verify_partition(targets,graph,changed)
  graph['Left'].add('Right')
  with self.assertRaises(ValueError):p.verify_partition(targets,graph,result)
 def test_cycles_and_aggregate_dependencies_refuse(self):
  graph={'Common':set(),'Left':{'Common'},'Right':{'Common'},'CnLaw':{'Left','Right'},'Main':{'CnLaw'}}
  weights={k:1 for k in graph}
  graph['Common'].add('Left')
  with self.assertRaises(ValueError):p.split_graph(set(graph),graph,weights,{'CnLaw','Main'})
  graph['Common']={'CnLaw'}
  with self.assertRaises(ValueError):p.split_graph(set(graph),graph,weights,{'CnLaw','Main'})
 def test_current_job_log_provenance(self):
  names=('producer','left','right');stem='a'*64
  jobs=[dict(name=f'Real law partition build ({phase})',id=i,run_id=3,head_sha='commit',status='completed',conclusion='success') for i,phase in enumerate(names)]
  log=lambda i:f'2026-12-31T12:00:01.000Z PARTITION_PACKET {names[i]} 123 {stem}\n'
  self.assertEqual(wait.collect(jobs,log,'3','commit'),{x:('123',stem) for x in names})
  for wrong in ('run','source','failed','duplicate'):
   wrong_jobs=[dict(z) for z in jobs]
   if wrong=='run':wrong_jobs[0]['run_id']=4
   if wrong=='source':wrong_jobs[0]['head_sha']='other'
   if wrong=='failed':wrong_jobs[0]['conclusion']='failure'
   wrong_log=(lambda i:log(i)+log(i)) if wrong=='duplicate' else log
   with self.assertRaises(ValueError):wait.collect(wrong_jobs,wrong_log,'3','commit')
  jobs[0]['status']='in_progress'
  self.assertIsNone(wait.collect(jobs,log,'3','commit'))
 def test_scan_failed_sibling_before_accessing_logs(self):
  names=('producer','left','right')
  jobs=[dict(name=f'Real law partition build ({phase})',id=i,run_id=3,head_sha='commit',
             status='completed',conclusion='success') for i,phase in enumerate(names)]
  requested=[]
  def no_log(i):
   requested.append(i)
   raise AssertionError('logs should not be requested before all phases pass')
  jobs[1].update(status='in_progress', conclusion=None)
  self.assertIsNone(wait.collect(jobs,no_log,'3','commit'))
  jobs[2].update(status='completed', conclusion='failure')
  with self.assertRaisesRegex(ValueError,'partition job not successful: right'):
   wait.collect(jobs,no_log,'3','commit')
  # A missing earlier job must not hide a terminal failed later one.
  with self.assertRaisesRegex(ValueError,'partition job not successful: right'):
   wait.collect([jobs[0],jobs[2]],no_log,'3','commit')
  self.assertEqual(requested,[])
  with self.assertRaisesRegex(ValueError,'ambiguous partition job'):
   wait.collect(jobs+[jobs[0]],no_log,'3','commit')

class PartitionRuntimeTests(unittest.TestCase):
 def test_image_metadata_does_not_authorize_incompatible_identity(self):
  ident=dict(repo="1",run="2",attempt="1",commit="c",tree="t",package_identity="p",
             runtime={"bin/lean":"lean-hash"},version="v",abi=dict(os="ubuntu26",
             machine="x86_64",libc=["glibc","2.41"],loader={"bin/lean":{"system/libc":"x"}},
             native_tools={"cc":"y"},flags={"CFLAGS":""},loader_search=["hosted-toolcache/Python/lib"]))
  producer=dict(identity=ident,runner_image="ubuntu26@20261220")
  consumer=dict(identity=json.loads(json.dumps(ident)),runner_image="ubuntu26@20261214")
  trial.assert_identity(producer["identity"],consumer["identity"],"common","common")
  for field in ident:
   with self.subTest(field=field):
    wrong=copy.deepcopy(ident);wrong[field]="different"
    with self.assertRaisesRegex(ValueError,"cross-run/source/runtime receipt"):
     trial.assert_identity(wrong,ident,"common","common")
  for field in ident["abi"]:
   with self.subTest(abi=field):
    wrong=copy.deepcopy(ident);wrong["abi"][field]="different"
    with self.assertRaisesRegex(ValueError,"cross-run/source/runtime receipt"):
     trial.assert_identity(wrong,ident,"common","common")
  with self.assertRaisesRegex(ValueError,"cross-run/source/runtime receipt"):
   trial.assert_identity(ident,ident,"left","common")
 def test_loader_entries_and_unknown_dependencies(self):
  row=["linux-vdso.so.1 (0x123)","libc.so.6 => /usr/lib/x86_64-linux-gnu/libc.so.6 (0x456)",
       "/lib64/ld-linux-x86-64.so.2 (0x789)"]
  self.assertEqual(trial.loader_paths(row),["/usr/lib/x86_64-linux-gnu/libc.so.6","/lib64/ld-linux-x86-64.so.2"])
  for wrong in ([],["libX.so => not found"],["not a dynamic executable"],["relative (0x123)"]):
   with self.assertRaises(ValueError):trial.loader_paths(wrong)
  self.assertEqual(trial.loader_paths(["statically linked"]),[])
 def test_loader_search_canonical_and_injection_refusal(self):
  with tempfile.TemporaryDirectory() as td:
   base=P(td).resolve();host=base/"hosted";host.mkdir()
   py=host/"Python";py.mkdir();other=base/"untrusted";other.mkdir()
   roots=[("hosted-toolcache",host)]
   # On Linux this environment has colon separated paths; Windows path
   # drives cannot faithfully reproduce it. Canonical path proof is common.
   self.assertEqual(trial.canonical_runtime_path(py,roots),"hosted-toolcache/Python")
   with self.assertRaises(ValueError):trial.canonical_runtime_path(other,roots)
   with self.assertRaises(ValueError):trial.loader_search(roots,{"LD_PRELOAD":"bad"})
   with self.assertRaises(ValueError):trial.loader_search(roots,{"LD_AUDIT":"bad"})
   with self.assertRaises(ValueError):trial.loader_search(roots,{"LD_LIBRARY_PATH":"relative"})
   self.assertEqual(trial.loader_search(roots,{}),[])
   if trial.platform.system()=="Linux":
    self.assertEqual(trial.loader_search(roots,{"LD_LIBRARY_PATH":str(py)}),["hosted-toolcache/Python"])
 def test_no_native_packet_payloads(self):
  actual=trial.allowed("Example").union(trial.pkg.artifact_names("Example"))
  self.assertIn("lib/lean/Example.olean",actual)
  self.assertIn("ir/Example.c",actual)
  for name in ("Example.o","Example.c.o","Example.so","Example.a","Example.dll","Example.exe","Example.dynlib"):
   self.assertFalse(any(p.endswith("/"+name) for p in actual),name)

if __name__=='__main__':unittest.main()
