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
 def test_reused_process_group_is_never_killed(self):
  from unittest.mock import Mock
  proc=Mock(pid=99)
  with patch.object(r.os,'getpgrp',return_value=1,create=True),patch.object(r.os,'killpg',create=True) as kill,patch.object(r,'group_identity',side_effect=[{100:10},{100:11}]):
   r.stop_group(proc)
  kill.assert_called_once_with(99,r.signal.SIGTERM)
if __name__=='__main__':unittest.main()
