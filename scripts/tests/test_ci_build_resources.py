from pathlib import Path
import tempfile,unittest
from unittest.mock import patch
from scripts.verification import ci_build_resources as r
class ResourceTests(unittest.TestCase):
 def test_memory_uses_limiting_cgroup(self):
  with tempfile.TemporaryDirectory() as d:
   root=Path(d);proc=root/'proc';cg=root/'cg';(proc/'self').mkdir(parents=True);(cg/'runner').mkdir(parents=True)
   (proc/'meminfo').write_text('MemAvailable: 10485760 kB\n')
   (proc/'self/cgroup').write_text('0::/runner\n')
   (cg/'runner/memory.max').write_text(str(8*r.GIB));(cg/'runner/memory.current').write_text(str(7*r.GIB+100))
   (cg/'runner/memory.events').write_text('oom 0\noom_kill 0\n')
   v=r.memory_snapshot(proc,cg);self.assertEqual(v['available'],r.GIB-100);self.assertEqual(v['limiting'],'cgroup:runner')
 def test_observe_actual_own_compiler_children(self):
  with tempfile.TemporaryDirectory() as d:
   p=Path(d)
   for pid,group,comm,args in [(100,99,'lean',b'lean\0--setup\0x'),(101,99,'lake',b'lake'),(102,98,'lean',b'lean\0-o\0y')]:
    f=p/str(pid);f.mkdir();(f/'stat').write_text(f'{pid} ({comm}) S 1 {group} {group} '+'0 '*15+'20')
    (f/'comm').write_text(comm);(f/'status').write_text('VmRSS: 100 kB\n');(f/'cmdline').write_bytes(args)
   v=r.group_processes(99,p);self.assertEqual(v['count'],2);self.assertEqual(v['compiler_count'],1);self.assertEqual(v['rss_sum'],200*1024)
 def test_exact_ordinary_lean_error_not_stock_stale_or_other_source(self):
  with tempfile.TemporaryDirectory() as d:
   root=Path(d);src=root/'CnLaw'/'Example.lean'
   x=r.OrdinaryLeanDiagnostic(root)
   x.feed('✖ [2335/2348] Building CnLaw.Example')
   x.feed('error: target is out-of-date and needs to be rebuilt')
   self.assertIsNone(x.actual)
   x.feed(f'trace: .> /bin/lean {src} -o /tmp/out.olean --json')
   x.feed('error: CnLaw/Other.lean:48:69: Other source')
   self.assertIsNone(x.actual)
   x.feed('warning: CnLaw/Example.lean:48:69: Tactic warning')
   self.assertIsNone(x.actual)
   x.feed('error: CnLaw/Example.lean:48:69: Tactic `decide` proved false')
   self.assertEqual(x.actual,('CnLaw/Example.lean','error: CnLaw/Example.lean:48:69: Tactic `decide` proved false'))
   y=r.OrdinaryLeanDiagnostic(root)
   y.feed(f'trace: .> /bin/lean {src} -o /tmp/out.olean --json')
   y.feed('error: CnLaw/Example.lean:48:69: Tactic error')
   self.assertIsNone(y.actual)
   self.assertEqual(r.compiler_source([b'lean',str(src).encode(),b'-o',b'/tmp/out.olean'],root),'CnLaw/Example.lean')
   self.assertIsNone(r.compiler_source([b'lean',str(root.parent/'Elsewhere.lean').encode()],root))
 def test_mixed_actual_error_never_bisects(self):
  calls=[]
  def execute(row,threads,stock):
   calls.append(row);raise RuntimeError('actual ordinary Lean error, no resource retry')
  with patch.object(r,'wait_admission'),self.assertRaisesRegex(RuntimeError,'ordinary Lean error'):
   r.recover_batch(['bad-proof','memory-heavy'],2,execute)
  self.assertEqual(calls,[['bad-proof','memory-heavy']])
 def test_resume_completed_only_after_stock_and_split_pending(self):
  calls=[];completed={'a','b'}
  def execute(row,threads,stock):
   calls.append((tuple(row),threads,stock))
   if len(calls)==1:raise r.ResourceStop('hard-memory',{})
   if stock:return 0 if set(row)<=completed else 3
   completed.update(row);return 0
  with patch.object(r,'wait_admission'):
   cap=r.recover_batch(['a','b','c','d'],2,execute)
  self.assertEqual(cap,1)
  self.assertEqual(calls,[(('a','b','c','d'),2,False),(('a','b'),1,True),(('c','d'),1,True),(('c','d'),1,False)])
  self.assertEqual(completed,{'a','b','c','d'})
 def test_real_failure_and_singleton_stop_not_retried(self):
  for error in [RuntimeError('real proof error'),r.ResourceStop('hard-memory',{})]:
   calls=[]
   def execute(row,threads,stock):
    calls.append(row);raise error
   with patch.object(r,'wait_admission'),self.assertRaises(RuntimeError):
    r.recover_batch(['one'],1,execute)
   self.assertEqual(len(calls),1)
 def test_repeated_verified_single_ordinary_dependency_stops_without_bisection(self):
  calls=[]
  identity={'source':'CnLaw/Shared.lean','source_sha256':'a','compiler_invocation_sha256':'b'}
  def execute(row,threads,stock):
   calls.append((tuple(row),threads,stock))
   if stock:return 3
   if threads==2:raise r.ResourceStop('soft-memory',{})
   raise r.ResourceStop('hard-memory',{'single_ordinary_compiler':identity})
  with patch.object(r,'wait_admission'),self.assertRaisesRegex(RuntimeError,'repeated single ordinary compiler exceeds memory budget: CnLaw/Shared.lean') as ex:
   r.recover_batch(list('abcdefgh'),2,execute)
  self.assertIsInstance(ex.exception.__cause__,r.ResourceStop)
  self.assertEqual(ex.exception.__cause__.reason,'hard-memory')
  self.assertEqual(calls,[(tuple('abcdefgh'),2,False),(tuple('abcd'),1,True),(tuple('abcd'),1,False),(tuple('ab'),1,True),(tuple('ab'),1,False)])
 def test_different_or_uncertain_single_failure_keeps_stock_recovery(self):
  ids=[{'source':'A.lean','source_sha256':'a','compiler_invocation_sha256':'b'},
       {'source':'A.lean','source_sha256':'changed','compiler_invocation_sha256':'b'},
       {'source':'A.lean','source_sha256':'changed','compiler_invocation_sha256':'new'}]
  for reasons in [('hard-memory','hard-memory'),('hard-memory','soft-memory'),('hard-memory','memory-admission')]:
   calls=[];ordinary=0
   def execute(row,threads,stock):
    nonlocal ordinary
    calls.append((tuple(row),threads,stock))
    if stock:return 3
    ordinary+=1
    if ordinary<=2:raise r.ResourceStop(reasons[ordinary-1],{'single_ordinary_compiler':ids[ordinary-1]})
    return 0
   with patch.object(r,'wait_admission'):
    self.assertEqual(r.recover_batch(list('abcdefgh'),1,execute),1)
   self.assertGreater(ordinary,2)
 def test_single_compiler_identity_rejects_incomplete_or_mismatched_observation(self):
  self.assertIsNone(r.single_ordinary_compiler({'compiler_count':2},Path('.'),99))
  self.assertIsNone(r.single_ordinary_compiler({'compiler_count':1,'top':[]},Path('.'),99))
  self.assertIsNone(r.single_ordinary_compiler({'compiler_count':1,'top':[{'compiler':True,'source':'A.lean','session':98,'rss':1}]},Path('.'),99))
 def test_single_compiler_identity_seals_actual_process_source_and_invocation(self):
  with tempfile.TemporaryDirectory() as d:
   root=Path(d);proc=root/'proc';p=proc/'100';p.mkdir(parents=True)
   src=root/'CnLaw'/'Shared.lean';src.parent.mkdir();src.write_bytes(b'def x := 1')
   (p/'stat').write_text('100 (lean) S 1 99 99 '+'0 '*15+'20')
   (p/'exe').write_bytes(b'compiler')
   argv=b'lean\0'+str(src).encode()+b'\0-o\0out.olean'
   (p/'cmdline').write_bytes(argv)
   row={'compiler':True,'source':'CnLaw/Shared.lean','session':99,'rss':1,'pid':100,'start_ticks':20}
   group={'compiler_count':1,'top':[row]}
   original=r.single_ordinary_compiler(group,root,99,proc)
   self.assertIsNotNone(original)
   self.assertEqual(original,r.single_ordinary_compiler(group,root,99,proc))
   src.write_bytes(b'def x := 2')
   changed=r.single_ordinary_compiler(group,root,99,proc)
   self.assertNotEqual(original['source_sha256'],changed['source_sha256'])
   (p/'cmdline').write_bytes(argv+b'\0--json')
   invoked=r.single_ordinary_compiler(group,root,99,proc)
   self.assertNotEqual(changed['compiler_invocation_sha256'],invoked['compiler_invocation_sha256'])
   row['start_ticks']=21
   self.assertIsNone(r.single_ordinary_compiler(group,root,99,proc))
 def test_nonresource_never_retry_or_fake_stock_success(self):
  with patch.object(r,'wait_admission'):
   with self.assertRaises(RuntimeError):
    r.recover_batch(['one','two'],2,lambda *_:4,resume=True)
   def wrong(*_):raise r.ResourceStop('unknown',{})
   with self.assertRaises(r.ResourceStop):r.recover_batch(['one','two'],2,wrong)
 def test_final_stock_splits_only_resource_interruption(self):
  calls=[]
  def stock(row):
   calls.append(tuple(row))
   if len(row)>1:raise r.ResourceStop('hard-memory',{})
   return 0
  with patch.object(r,'wait_admission'):
   r.verify_stock(['a','b'],stock)
   with self.assertRaises(RuntimeError):r.verify_stock(['a','b'],lambda _:3)
  self.assertEqual(calls,[('a','b'),('a',),('b',)])
 def test_ordinary_nonzero_return_cannot_become_success(self):
  with self.assertRaises(RuntimeError):
   r.recover_batch(['a','b'],2,lambda *_:3)
 def test_stricter_profile_admission_without_invocation(self):
  with patch.object(r,'memory_snapshot',return_value={'available':7*r.GIB}), patch.object(r.sp,'Popen') as spawn:
   with self.assertRaises(r.ResourceStop):
    r.run_command(['profile'],Path('.'),resource_floor=4*r.GIB,max_group_rss=5*r.GIB,sample_interval=.1)
   spawn.assert_not_called()
  with self.assertRaises(ValueError):
   r.run_command(['profile'],Path('.'),resource_floor=0)
 def test_profile_owned_rss_cap_is_fatal(self):
  from unittest.mock import Mock
  proc=Mock(pid=99);proc.poll.return_value=None
  group={'rss_sum':6*r.GIB,'lean_count':1,'compiler_count':0}
  with patch.object(r,'memory_snapshot',return_value={'available':10*r.GIB}), \
       patch.object(r,'group_processes',return_value=group),patch.object(r.sp,'Popen',return_value=proc), \
       patch.object(r,'stop_group') as stop:
   with self.assertRaisesRegex(RuntimeError,'hard-rss-cap'):
    r.run_command(['profile'],Path('.'),resource_floor=4*r.GIB,max_group_rss=5*r.GIB,sample_interval=.1)
   stop.assert_called_with(proc)
 def test_reused_process_group_is_never_killed(self):
  from unittest.mock import Mock
  proc=Mock(pid=99)
  with patch.object(r.os,'getpgrp',return_value=1,create=True),patch.object(r.os,'killpg',create=True) as kill,patch.object(r,'group_identity',side_effect=[{100:10},{100:11}]):
   r.stop_group(proc)
  kill.assert_called_once_with(99,r.signal.SIGTERM)
if __name__=='__main__':unittest.main()
