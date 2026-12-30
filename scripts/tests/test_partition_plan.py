from pathlib import Path as P
import unittest
from scripts.verification import partition_plan as p, partition_wait as wait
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
if __name__=='__main__':unittest.main()
