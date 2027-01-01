from pathlib import Path as P
import unittest
import copy, json, tempfile
from unittest.mock import patch
from scripts.verification import partition_plan as p, partition_wait as wait, partition_trial as trial, national_trial as national
from verification import ci_build_resources as resources
class PartitionTests(unittest.TestCase):
 def test_partition_readmits_original_cap_once_on_fresh_serial_successes(self):
  # Actual recover_batch logic, including stock retry; caps never exceed the
  # original configured ceiling. Right lane previously stayed serial forever.
  from verification.ci_build_resources import GIB,ResourceStop
  for available,minimum,compiler,expected in [
      (20*GIB,13*GIB,1,[2,1,1,1,2,1,1,1,1]),
      (3*GIB,13*GIB,1,[2,1,1,1,1,1,1,1]),
      (20*GIB,3*GIB,1,[2,1,1,1,1,1,1,1]),
      (None,13*GIB,1,[2,1,1,1,1,1,1,1]),
      (20*GIB,13*GIB,0,[2,1,1,1,1,1,1,1])]:
   calls=[];stops=[]
   def execute(args,*,label,threads,allow_stale=False,completed=None):
    if allow_stale:return 3
    target=args[-1];calls.append(threads)
    if threads==2 and target in ('+A:olean','+D:olean'):
     stops.append(target)
     raise ResourceStop("soft-memory",{})
    if completed is not None:
     completed.update(peak_rss_sum=2*GIB,min_free_bytes=minimum,peak_compiler_count=compiler)
    return 0
   with patch.object(trial,'run',side_effect=execute),patch.object(trial,'wait_admission'),patch.object(resources,'wait_admission'),patch.object(trial,'memory_snapshot',return_value={"available":available}):
    trial.build(list("ABCDEFG"),maximum_threads=2,limit=1)
   self.assertEqual(calls,expected)
   self.assertEqual(stops,['+A:olean','+D:olean'] if len(expected)==9 else ['+A:olean'])

 def test_binutils_diagnostic_matches_resolved_path_and_keeps_exact_digest(self):
  from subprocess import CalledProcessError, TimeoutExpired
  path=P("/usr/bin/x86_64-linux-gnu-as");digest="a"*64
  rows=["binutils-common: /elsewhere\nbinutils-x86-64-linux-gnu:amd64: "+str(path)+"\n",
        "binutils-x86-64-linux-gnu:amd64\t2.45-1ubuntu1\tamd64\tii "]
  with patch.object(trial.sp,"check_output",side_effect=rows) as command:
   row=trial.native_package_diagnostic(path,digest)
   self.assertEqual(row["sha"],digest)
   self.assertEqual(row["metadata"],"reported")
   self.assertEqual(row["packages"],[{"package":"binutils-x86-64-linux-gnu:amd64","version":"2.45-1ubuntu1","architecture":"amd64","status":"ii"}])
   self.assertEqual(command.call_args_list[0].args[0],["dpkg-query","-S",str(path)])
   self.assertEqual(command.call_args_list[1].args[0][-1],"binutils-x86-64-linux-gnu:amd64")
  for exc in [FileNotFoundError(),CalledProcessError(1,["dpkg-query"]),TimeoutExpired(["dpkg-query"],3)]:
   with patch.object(trial.sp,"check_output",side_effect=exc):
    self.assertEqual(trial.native_package_diagnostic(path,digest),{"path":str(path),"sha":digest,"packages":[],"metadata":"unavailable"})
  with patch.object(trial.sp,"check_output",return_value="other: /different"):
   self.assertEqual(trial.native_package_diagnostic(path,digest)["metadata"],"unowned")
 def test_restored_native_dependencies_require_ordinary_local_completion_and_final_stock(self):
  modules=['Package.Module','Shared.Module'];receipts=[{'phase':'common'},{'phase':'left'}]
  probe=['lake','--no-build','--no-cache','--rehash','build','+Package.Module:olean','+Shared.Module:olean']
  ordinary=['lake','--no-cache','build','+Package.Module:olean','+Shared.Module:olean']
  final=['lake','--no-build','--no-cache','build','+Package.Module:olean','+Shared.Module:olean']
  with patch.object(resources,'wait_admission'),patch.object(trial,'wait_admission'),patch.object(trial,'verify_restored_projects') as check,patch.object(trial,'run',side_effect=[3,0,0]) as run:
   trial.complete_restored_targets(modules,receipts)
   self.assertEqual([c.args[0] for c in run.call_args_list],[probe,ordinary,final])
   self.assertEqual([c.kwargs['threads'] for c in run.call_args_list],[1,1,1])
   self.assertEqual([c.kwargs.get('allow_stale',False) for c in run.call_args_list],[True,False,False])
   self.assertEqual([c.args[0] for c in check.call_args_list],receipts)
  with patch.object(resources,'wait_admission'),patch.object(trial,'wait_admission'),patch.object(trial,'verify_restored_projects') as check,patch.object(trial,'run',side_effect=[0,0]) as run:
   trial.complete_restored_targets(modules,receipts)
   self.assertEqual([c.args[0] for c in run.call_args_list],[probe,final])
   self.assertEqual(check.call_count,2)
  for statuses in ([1],[3,RuntimeError('actual proof failure')],[3,0,3]):
   with patch.object(resources,'wait_admission'),patch.object(trial,'wait_admission'),patch.object(trial,'verify_restored_projects') as check,patch.object(trial,'run',side_effect=statuses) as run:
    with self.assertRaises(RuntimeError):trial.complete_restored_targets(modules,receipts)
    self.assertEqual(run.call_count,len(statuses))
    check.assert_not_called()
 def test_restored_project_artifacts_cannot_change_during_local_completion(self):
  with tempfile.TemporaryDirectory() as td:
   file=P(td)/'real-producer.olean';file.write_bytes(b'producer')
   name='project/lib/lean/Shared.olean'
   rec={'phase':'common','plan':{'groups':{'common':['Shared']}},'files':{name:{'sha':trial.digest(file)}}}
   with patch.object(trial,'project_rows',return_value={name:file}) as rows:
    trial.verify_restored_projects(rec)
    rows.assert_called_once_with(['Shared'])
    file.write_bytes(b'changed')
    with self.assertRaisesRegex(ValueError,'common build output changed'):trial.verify_restored_projects(rec)
 def test_required_core_consumes_only_exact_verified_matrix_and_runs_original_proof(self):
  import os
  from contextlib import ExitStack
  sha="a"*40
  env=dict(GITHUB_EVENT_NAME="workflow_dispatch",GITHUB_REPOSITORY="lean-cn-law/lean-cn-law",
           GITHUB_RUN_ID="2",GITHUB_RUN_ATTEMPT="3",GITHUB_SHA=sha,
           APPROVED_CORE_MATRIX_SHA=sha,CORE_MATRIX_RESULT="success",CORE_MATRIX_IDENTITY=f"2:3:{sha}")
  ci=national.ci
  self.assertTrue(ci.verified_core_matrix("core",sha,env))
  self.assertFalse(ci.verified_core_matrix("core",sha,{}))
  for key,value in (("GITHUB_EVENT_NAME","pull_request"),("GITHUB_REPOSITORY","fork/repo"),
                    ("GITHUB_SHA","b"*40),("APPROVED_CORE_MATRIX_SHA","b"*40),
                    ("CORE_MATRIX_RESULT","skipped"),("CORE_MATRIX_RESULT","failure"),
                    ("CORE_MATRIX_IDENTITY",""),("CORE_MATRIX_IDENTITY",f"2:2:{sha}"),
                    ("CORE_MATRIX_IDENTITY",f"9:3:{sha}"),("CORE_MATRIX_IDENTITY","2:3:"+"b"*40),
                    ("CNLAW_CORE_RESIDENT_REQUEST","true")):
   with self.assertRaises(ValueError):ci.verified_core_matrix("core",sha,dict(env,**{key:value}))
  with self.assertRaises(ValueError):ci.verified_core_matrix("national",sha,env)
  with self.assertRaises(ValueError):ci.verified_core_matrix("core",sha,{"CORE_MATRIX_IDENTITY":env["CORE_MATRIX_IDENTITY"]})
  workflow=(national.ROOT/".github/workflows/ci.yml").read_text(encoding="utf-8")
  marker="          python3 scripts/verification/run_ci_workers.py core <<'CHECKS'\n"
  self.assertEqual(workflow.count(marker),1)
  script="\n".join(line[10:] for line in workflow.split(marker,1)[1].split("          CHECKS\n",1)[0].splitlines())
  for command in ("python3 scripts/verify_all.py --stage core-proofs",'python3 scripts/verification/check_architecture_imports.py --base "$base"','python3 scripts/check_semantics_conformance.py --base "$base"'):
   self.assertIn(command,script)
  with ExitStack() as stack:
   stack.enter_context(patch.dict(os.environ,env,clear=True))
   stack.enter_context(patch.object(ci.subprocess,"check_output",return_value=sha+"\n"))
   stack.enter_context(patch.object(ci,"parallel_gates",return_value=False))
   stack.enter_context(patch.object(ci,"primary_env",return_value={}))
   run=stack.enter_context(patch.object(ci.subprocess,"run"))
   omitted=[stack.enter_context(patch.object(ci,n)) for n in ("prepare_regressions","checkout","seed_lake","run_regressions")]
   ci.run("core",script,sha)
   run.assert_called_once_with(["bash","-eo","pipefail","-c",script],cwd=ci.ROOT,check=True,env={})
   for item in omitted:item.assert_not_called()
   run.reset_mock()
   with patch.dict(os.environ,{"CORE_MATRIX_IDENTITY":""}):
    with self.assertRaises(ValueError):ci.run("core",script,sha)
   run.assert_not_called()
   for item in omitted:item.assert_not_called()
  with patch.object(national,"read_plan",return_value={}),self.assertRaises(ValueError):
   national.primary(P("plan"),P("seed"),"core",lane="core")
 def test_core_matrix_lane_identity_and_receipts_fail_closed(self):
  # Real current test discovery is the oracle. No fixed law or fixture count.
  cases=national.discover()
  matrix=national.rr.matrix_plan(cases,national.trial_scope("core"),other_parts=3)
  self.assertEqual(matrix["indices"],[0,2]);self.assertTrue(matrix["slots"])
  ident={"repo":"1","run":"2","attempt":"3","commit":"a"*40,"tree":"b"*40,"base":"c"*40,"lane":"core"}
  plan=dict(identity=ident,matrix=matrix,digest=national.rr.matrix_digest(matrix),warm_targets=["Kernel"],groups={"common":["Kernel"]})
  with tempfile.TemporaryDirectory() as td:
   path=P(td)/"plan.json";path.write_text(json.dumps(plan))
   with patch.object(national,"source_identity",return_value=ident):
    self.assertEqual(national.read_plan(path,"core"),plan)
    with self.assertRaisesRegex(ValueError,"wrong original regression shard scope"):national.read_plan(path,"national")
   for wrong in (dict(ident,lane="national"),dict(ident,commit="d"*40),dict(ident,attempt="8")):
    with patch.object(national,"source_identity",return_value=wrong):
     with self.assertRaises(ValueError):national.read_plan(path,"core")
  receipts=[dict(identity=ident,plan=plan["digest"],slot=s,selection=ids,successful=True) for s,ids in matrix["slots"].items()]
  national.rr.verify_matrix_receipts(cases,matrix,ident,receipts)
  wrong=[receipts[:-1],receipts+[receipts[0]],copy.deepcopy(receipts),copy.deepcopy(receipts),copy.deepcopy(receipts),copy.deepcopy(receipts)]
  wrong[2][0]["selection"]=[];wrong[3][0]["identity"]=dict(ident,lane="national");wrong[4][0]["identity"]=dict(ident,commit="f"*40);wrong[5][0]["slot"]="1-other-0"
  for items in wrong:
   with self.assertRaises(ValueError):national.rr.verify_matrix_receipts(cases,matrix,ident,items)
  with self.assertRaises(ValueError) as rejected:trial.assert_identity({"abi":{},"qualification_lane":"national"},{"abi":{},"qualification_lane":"core"},"common","common")
  self.assertNotIsInstance(rejected.exception,trial.PartitionABIIncompatible)
  job=dict(name="Core trial seed",run_id=2,head_sha=ident["commit"],status="completed",conclusion="success")
  national.verify_core_seed_job([job],ident)
  for bad in ([],[job,job],[dict(job,head_sha="f"*40)],[dict(job,conclusion="failure")],[dict(job,run_id=8)]):
   with self.assertRaises(ValueError):national.verify_core_seed_job(bad,ident)
 def test_primary_stage_routes_preserve_all_original_checks(self):
  commands={"national":["python3 scripts/verify_all.py --stage national",
                        "python3 scripts/verify_coverage.py --audit-independent --layer national --no-base --reuse-local-package-build"],
            "norm-verify":["python3 scripts/verify_all.py --stage norm-verify"]}
  for stage in commands:
   with patch.object(national,"read_plan",return_value={"exact":True}), patch.object(national,"install_seed") as seed, patch.object(national.ci,"primary_env",return_value={}), patch.object(national.subprocess,"run") as run:
    national.primary(P("plan"),P("seed"),stage)
    seed.assert_called_once_with({"exact":True},P("seed"),national.ROOT)
    self.assertEqual(run.call_count,1)
    self.assertEqual(run.call_args.args[0],["bash","-eo","pipefail","-c","\n".join(commands[stage])])
    self.assertTrue(run.call_args.kwargs["check"])
  packets=[P("producer"),P("left"),P("right")]
  with patch.object(national,"read_plan",return_value={"exact":True}), patch.object(national,"install_seed") as seed, patch.object(national.ci,"primary_env",return_value={}), patch.object(national.subprocess,"run") as run:
   national.primary(P("plan"),P("seed"),"norm-verify",packets)
   seed.assert_not_called()
   self.assertEqual(run.call_count,2)
   self.assertEqual(run.call_args_list[0].args[0][1:],["scripts/verification/partition_trial.py","assemble","producer","left","right"])
   self.assertTrue(all(c.kwargs["check"] for c in run.call_args_list))
   self.assertEqual(run.call_args_list[1].args[0][-1],commands["norm-verify"][0])
   run.reset_mock()
   run.side_effect=RuntimeError("stock receipt rejected")
   with self.assertRaisesRegex(RuntimeError,"stock receipt rejected"):
    national.primary(P("plan"),P("seed"),"norm-verify",packets)
   self.assertEqual(run.call_count,1)
   for stage,bad in (("national",packets),("norm-verify",packets[:2]),("unknown",None)):
    run.reset_mock()
    with self.assertRaises(ValueError):national.primary(P("plan"),P("seed"),stage,bad)
    run.assert_not_called()
 def test_partition_targets_include_exact_registered_discovery_support(self):
  from verification import norm_verify_generation as generation
  from unittest.mock import patch
  ordinary=['Ordinary','CnLaw','Main']
  reviewer='CnLaw.Semantics.Fixture.Tests.Independent'
  adapter='CnLaw.Semantics.Fixture.Tests.Comparison'
  discovery='CnLawNormVerify.Discovery'
  registrations={'groups':[{'imports':[reviewer],'discover_reviewers':[reviewer]}],
    'sources':[{'law':'fixture','edition':'current','comparisons':[{'adapter':adapter,'checks':['check']}]}]}
  with tempfile.TemporaryDirectory() as td:
   root=P(td)
   for name in (reviewer,adapter,discovery):
    source=root/trial.source_path_for_module(name)
    source.parent.mkdir(parents=True,exist_ok=True);source.write_text('-- actual test source\n')
   with patch.object(trial,'ROOT',root), patch.object(generation,'ROOT',root), \
        patch.object(generation,'load_registrations',return_value=registrations) as load, \
        patch.object(trial.verify,'project_lean_modules',return_value=ordinary):
    targets=sorted(set(ordinary)|{reviewer,adapter,discovery})
    self.assertEqual(trial.partition_targets(),targets)
    load.assert_called_with(root=root)
    graph={m:set() for m in targets}
    graph['CnLaw']={'Ordinary'};graph['Main']={'CnLaw'}
    graph[reviewer]={'Ordinary'};graph[adapter]={'Ordinary'}
    groups={'common':['Ordinary'],'left':[reviewer,discovery],'right':[adapter],'aggregate':['CnLaw','Main']}
    plan={'targets':targets,'graph':{m:sorted(ds) for m,ds in graph.items()},'groups':groups}
    trial.validate_plan(plan)
    for m in targets:
     with self.subTest(omitted=m),self.assertRaisesRegex(ValueError,'original core target inventory changed'):
      trial.validate_plan(dict(plan,targets=[n for n in targets if n!=m]))
    bad=copy.deepcopy(plan);bad['graph'][reviewer].append(adapter)
    with self.assertRaisesRegex(ValueError,'Sibling dependency'):trial.validate_plan(bad)
    for name in (reviewer,adapter,discovery):
     source=root/trial.source_path_for_module(name);contents=source.read_bytes();source.unlink()
     with self.subTest(missing_source=name),self.assertRaises(ValueError):trial.partition_targets()
     source.write_bytes(contents)
    broken=copy.deepcopy(registrations);broken['groups'][0]['imports']=[]
    load.return_value=broken
    with self.assertRaisesRegex(ValueError,'owned by its generated group'):trial.partition_targets()
    broken=copy.deepcopy(registrations);broken['sources'][0]['comparisons'][0]['adapter']='CnLaw.Semantics.Fixture.Ordinary'
    load.return_value=broken
    with self.assertRaisesRegex(ValueError,'test-only comparison adapter'):trial.partition_targets()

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
 def test_shared_producer_cost_is_serial(self):
  # C and D share B; placing them in opposite lanes artificially makes B
  # look cheap to an exclusive-lane score, but delays both behind the producer.
  graph={'A':set(),'B':{'A'},'C':{'B'},'D':{'B'},'E':{'A'},
         'All':{'A','B','C','D','E'}}
  weights={'A':8,'B':5,'C':9,'D':5,'E':12,'All':8}
  result=p.split_graph(set(graph),graph,weights,{'All'})
  p.verify_partition(set(graph),graph,result)
  self.assertEqual(result['common'],['A'])
  self.assertEqual({tuple(result['left']),tuple(result['right'])},{('B','C','D'),('E',)})
  cost=lambda names:sum(weights[name] for name in names)
  self.assertEqual(cost(result['common'])+max(cost(result[lane]) for lane in ('left','right')),27)
  # Same graph in reversed insertion order must produce the same plan.
  self.assertEqual(p.split_graph(set(graph),dict(reversed(list(graph.items()))),weights,{'All'}),result)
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
 def test_captured_raw_log_retry_is_narrow_and_never_displays_bytes(self):
  import subprocess,io
  from contextlib import redirect_stdout, redirect_stderr
  prefix="repos/lean-cn-law/lean-cn-law/actions"
  argv=["gh","api",prefix+"/jobs/123/logs"]
  denied=subprocess.CompletedProcess(argv,1,b"",b"the response contains terminal escape sequences; pass --allow-escape-sequences to output it anyway")
  raw=b"\x1b[31munsafe terminal stream\x1b[0m\n2026-12-31T12:00:01.000Z PARTITION_PACKET left 123 "+b"a"*64+b"\n"
  okay=subprocess.CompletedProcess(argv,0,raw,b"")
  out,err=io.StringIO(),io.StringIO()
  with redirect_stdout(out),redirect_stderr(err),patch.object(wait.sp,"run",side_effect=[denied,okay]) as run:
   self.assertEqual(wait.read_job_log(prefix,123),raw.decode())
   self.assertEqual([c.args[0] for c in run.call_args_list],[argv,argv+["--allow-escape-sequences"]])
   self.assertTrue(all(c.kwargs["stdout"]==subprocess.PIPE and c.kwargs["stderr"]==subprocess.PIPE for c in run.call_args_list))
  self.assertEqual(out.getvalue()+err.getvalue(),"")
  with patch.object(wait.sp,"run",return_value=okay) as run:
   wait.read_job_log(prefix,123)
   run.assert_called_once()
   self.assertEqual(run.call_args.args[0],argv)
  failed=subprocess.CompletedProcess(argv,1,b"",b"gh: Forbidden (HTTP 403)")
  with patch.object(wait.sp,"run",return_value=failed) as run:
   with self.assertRaisesRegex(RuntimeError,"retrieval failed"):wait.read_job_log(prefix,123)
   run.assert_called_once()
  pending=subprocess.CompletedProcess(argv,1,b"",b"gh: Not Found (HTTP 404)")
  with patch.object(wait.sp,"run",return_value=pending) as run,patch.object(wait.time,"sleep") as sleep:
   with self.assertRaises(wait.JobLogNotReady):wait.read_job_log(prefix,123)
   self.assertEqual(run.call_count,3);self.assertEqual(sleep.call_count,2)
 def test_raw_receipt_rejects_terminal_prefix_and_forged_duplicate(self):
  stem="a"*64
  names={"left":"Real law partition build (left)"}
  jobs=[dict(name=names["left"],id=1,run_id=3,head_sha="commit",status="completed",conclusion="success")]
  real=f"2026-12-31T12:00:01.000Z PARTITION_PACKET left 123 {stem}\n"
  other=f"2026-12-31T12:00:01.000Z \x1b[31mPARTITION_PACKET left 456 {stem}\x1b[0m\n"
  command=f"2026-12-31T12:00:01.000Z printf PARTITION_PACKET left 456 {stem}\n"
  self.assertEqual(wait.collect_named(jobs,lambda _:other+command+real,"3","commit",names,wait.PAT),{"left":("123",stem)})
  for log in (other,command,real+real):
   with self.assertRaisesRegex(ValueError,"ambiguous or missing"):
    wait.collect_named(jobs,lambda _:log,"3","commit",names,wait.PAT)
  national_pattern=wait.receipt_pattern("NATIONAL_PACKET","[0-9]+-other-[0-9]+")
  self.assertEqual(national_pattern.findall(real.replace("PARTITION_PACKET left","NATIONAL_PACKET 1-other-0")),[("1-other-0","123",stem)])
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
 def test_abi_only_packet_metadata_verified_without_payload_read(self):
  import os,zipfile
  ident=dict(repo="1",run="2",attempt="1",commit="c",tree="t",package_identity="p",
             runtime={"bin/lean":"lean-hash"},version="v",abi={"native_tools":{"cc":"a"*64}})
  other=copy.deepcopy(ident)
  other["abi"]["native_tools"]["cc"]="b"*64
  plan={"groups":{"common":["Example"]}}
  pieces={"project/lib/lean/Example"+s:b"never read" for s in (".olean",".olean.hash",".trace")}
  with tempfile.TemporaryDirectory() as td, patch.dict(os.environ,ImageOS="ubuntu26",ImageVersion="local"):
   root=P(td);file=root/"packet.zip";dest=root/"extract"
   def packet(identity,phase="common",malformed=False):
    rows={q:{"size":len(v),"sha":trial.sha(v)} for q,v in pieces.items()}
    if malformed:rows.pop(next(iter(rows)))
    rec={"identity":identity,"phase":phase,"plan":plan,"runner_image":"older","files":rows}
    with zipfile.ZipFile(file,"w") as z:
     z.writestr("receipt.json",json.dumps(rec))
     for q,v in pieces.items():z.writestr(q,v)
   packet(other)
   accessed=[]
   original=zipfile.ZipFile.open
   def observe(z,name,*args,**kwargs):
    accessed.append(name)
    return original(z,name,*args,**kwargs)
   with patch.object(zipfile.ZipFile,"open",observe):
    with self.assertRaises(trial.PartitionABIIncompatible) as rejected:
     trial.read_packet(file,ident,"common",dest,plan_validator=lambda p:self.assertEqual(p,plan))
    self.assertEqual(rejected.exception.validated_receipt["plan"],plan)
    self.assertEqual(accessed,["receipt.json"])
    self.assertFalse(dest.exists())
    for field in ("repo","run","attempt","commit","tree","package_identity","runtime","version"):
     bad=copy.deepcopy(other);bad[field]="wrong";packet(bad)
     with self.assertRaises(ValueError) as rejected:
      trial.read_packet(file,ident,"common",dest,plan_validator=lambda p:self.fail("wrong source"))
     self.assertNotIsInstance(rejected.exception,trial.PartitionABIIncompatible)
    packet(other,"left")
    with self.assertRaises(ValueError) as rejected:trial.read_packet(file,ident,"common",dest,plan_validator=lambda p:self.fail("wrong phase"))
    self.assertNotIsInstance(rejected.exception,trial.PartitionABIIncompatible)
    packet(other,malformed=True)
    with self.assertRaisesRegex(ValueError,"archive inventory mismatch") as rejected:
     trial.read_packet(file,ident,"common",dest,plan_validator=lambda p:None)
    self.assertNotIsInstance(rejected.exception,trial.PartitionABIIncompatible)
    packet(other)
    with self.assertRaisesRegex(ValueError,"different plan"):
     trial.read_packet(file,ident,"common",dest,plan_validator=lambda p:(_ for _ in ()).throw(ValueError("different plan")))
    self.assertFalse(dest.exists())
 def test_partition_local_abi_rebuild_exact_plan_and_stock(self):
  plan={'groups':{'common':['Shared'],'left':['Left'],'right':['Right']},
        'graph':{'Shared':[],'Left':['Shared'],'Right':['Shared']}}
  with patch.object(trial,'discover',return_value=plan) as discover, \
       patch.object(trial,'package_targets',return_value=['Pkg']) as pkg, \
       patch.object(trial,'build') as build:
   trial.complete_local_partition(plan,('common','right'))
   self.assertEqual([c.args[0] for c in build.call_args_list],[['Pkg'],['Shared'],['Right'],['Pkg','Right','Shared']])
   self.assertTrue(build.call_args_list[-1].kwargs['stock'])
   build.reset_mock();discover.return_value={'different':'actual'}
   with self.assertRaisesRegex(ValueError,'different actual local partition plan'):
    trial.complete_local_partition(plan,('common','right'))
   build.assert_not_called()
   discover.return_value=plan;build.side_effect=[None,RuntimeError('proof failure')]
   with self.assertRaisesRegex(RuntimeError,'proof failure'):
    trial.complete_local_partition(plan,('common','right'))
   self.assertEqual(build.call_count,2)
 def test_partition_abi_metadata_only_never_installs_on_worker_or_assembly(self):
  from contextlib import ExitStack
  ident={'exact':'identity'};plan={'groups':{'common':['Shared'],'left':['Left'],'right':['Right']}}
  common={'plan':plan};left={'plan':plan,'producer_sha':'packet-hash'};right=dict(left)
  for phase,args,received,expected in (
    ('right',['common','output'],[(common,False)],('common','right')),
    ('assemble',['common','left','right'],[(common,False),(left,False),(right,True)],('common','left','right'))):
   with tempfile.TemporaryDirectory() as td, ExitStack() as stack:
    root=P(td);(root/'.lake').mkdir()
    stack.enter_context(patch.object(trial,'ROOT',root))
    stack.enter_context(patch.object(trial.sys,'argv',['partition_trial.py',phase,*args]))
    for name,options in (('identity',{'return_value':ident}),('resolve_packages',{}),
      ('receive_partition',{'side_effect':received}),('complete_local_partition',{}),('install_packages',{}),
      ('install_projects',{}),('complete_restored_targets',{}),('project_rows',{'return_value':{}}),
      ('packet',{}),('digest',{'return_value':'packet-hash'})):
     stack.enter_context(patch.object(trial,name,**options))
    trial.main()
    trial.complete_local_partition.assert_called_once_with(plan,expected)
    trial.install_packages.assert_not_called();trial.install_projects.assert_not_called()
    trial.complete_restored_targets.assert_not_called()
    if phase=='right':
     trial.packet.assert_called_once_with(P('output'),ident,'right',plan,{},'packet-hash')
    else:
     trial.packet.assert_not_called();trial.complete_local_partition.reset_mock()
     trial.receive_partition.side_effect=[(common,True),(left,False),(dict(right,producer_sha='wrong'),True)]
     with self.assertRaisesRegex(ValueError,'different dependency plan/producer'):trial.main()
     trial.complete_local_partition.assert_not_called()
 def test_mixed_abi_uses_only_authenticated_common_and_matching_sides(self):
  from contextlib import ExitStack
  plan={'groups':{'common':['Shared'],'left':['Left'],'right':['Right']},
        'graph':{'Shared':[],'Left':['Shared'],'Right':['Shared']}}
  common={'plan':plan,'phase':'common'}
  left={'plan':plan,'phase':'left'};right={'plan':plan,'phase':'right'}
  stage=P('stage')
  for l,r in ((True,False),(False,True),(False,False),(True,True)):
   with self.subTest(left=l,right=r),ExitStack() as stack:
    for name,options in (('discover',{'return_value':plan}),('package_targets',{'return_value':['Pkg']}),
      ('install_packages',{}),('install_projects',{}),('complete_restored_targets',{}),
      ('verify_restored_projects',{}),('complete_local_partition',{}),('build',{})):
     stack.enter_context(patch.object(trial,name,**options))
    parts=[(stage/'left',left,l),(stage/'right',right,r)]
    trial.assemble_partition(stage,common,True,parts)
    retained=[common]+[part for _,part,usable in parts if usable]
    trial.install_packages.assert_called_once_with(stage/'common',common)
    self.assertEqual([c.args[1] for c in trial.install_projects.call_args_list],retained)
    warm=sorted({'Pkg'}.union(*(plan['groups'][part['phase']] for part in retained)))
    trial.complete_restored_targets.assert_called_once_with(warm,retained)
    missing=[part['phase'] for _,part,usable in parts if not usable]
    if missing:
     self.assertEqual([c.args[0] for c in trial.build.call_args_list],
       [plan['groups'][phase] for phase in missing]+[['Left','Pkg','Right','Shared']])
     self.assertTrue(trial.build.call_args_list[-1].kwargs['stock'])
     self.assertEqual([c.args[0] for c in trial.verify_restored_projects.call_args_list],retained)
     trial.discover.assert_called_once()
    else:
     trial.build.assert_not_called();trial.discover.assert_not_called()
    trial.complete_local_partition.assert_not_called()
 def test_mixed_actual_packets_read_only_compatible_payloads(self):
  import os,zipfile
  from contextlib import ExitStack
  # Real receipt/zip readers, with the same mismatch shape as hosted
  # 20261220.41.1 versus 20261214.36.1 (ar/as/ld only).
  ident=dict(repo="1",run="2",attempt="1",commit="c",tree="t",package_identity="p",
             runtime={"bin/lean":"lean-hash"},version="v",abi={"native_tools":{"ar":"a"*64,"as":"b"*64,"ld":"c"*64}})
  other=copy.deepcopy(ident);other['abi']['native_tools']={'ar':'d'*64,'as':'e'*64,'ld':'f'*64}
  plan={'groups':{'common':['Shared'],'left':['Left'],'right':['Right']},
        'graph':{'Shared':[],'Left':['Shared'],'Right':['Shared']}}
  with tempfile.TemporaryDirectory() as td,patch.dict(os.environ,ImageOS='ubuntu26',ImageVersion='20261220.41.1'),ExitStack() as stack:
   root=P(td);(root/'.lake').mkdir();paths={phase:root/(phase+'.zip') for phase in plan['groups']}
   def write(phase,abi,producer=None,malformed=False,corrupt=False):
    pieces={'project/lib/lean/'+plan['groups'][phase][0]+suffix:b'actual piece' for suffix in ('.olean','.olean.hash','.trace')}
    rows={q:{'size':len(data),'sha':trial.sha(data)} for q,data in pieces.items()}
    if malformed:rows[next(iter(rows))]['sha']='bad'
    if corrupt:rows[next(iter(rows))]['sha']='0'*64
    rec={'identity':abi,'phase':phase,'plan':plan,'runner_image':'fixture','files':rows,'producer_sha':producer}
    with zipfile.ZipFile(paths[phase],'w') as z:
     z.writestr('receipt.json',json.dumps(rec))
     for q,data in pieces.items():z.writestr(q,data)
   write('common',ident);parent=trial.digest(paths['common']);write('left',ident,parent);write('right',other,parent)
   stack.enter_context(patch.object(trial,'ROOT',root))
   stack.enter_context(patch.object(trial.sys,'argv',['partition_trial.py','assemble',*(str(paths[p]) for p in ('common','left','right'))]))
   for name,options in (('identity',{'return_value':ident}),('resolve_packages',{}),('validate_plan',{}),('discover',{'return_value':plan}),('package_targets',{'return_value':[]}),('install_packages',{}),('install_projects',{}),('complete_restored_targets',{}),('verify_restored_projects',{}),('build',{})):
    stack.enter_context(patch.object(trial,name,**options))
   original=zipfile.ZipFile.open;accessed=[]
   def record(z,name,*a,**kw):
    accessed.append((P(z.filename).name,name));return original(z,name,*a,**kw)
   with patch.object(zipfile.ZipFile,'open',record):trial.main()
   self.assertEqual([name for file,name in accessed if file=='right.zip'],['receipt.json'])
   self.assertEqual([c.args[1]['phase'] for c in trial.install_projects.call_args_list],['common','left'])
   self.assertEqual([c.args[0] for c in trial.build.call_args_list],[['Right'],['Left','Right','Shared']])
   for phase,abi,kwargs,error in (('right',other,{'malformed':True},'invalid artifact receipt'),('left',ident,{'corrupt':True},'artifact digest mismatch')):
    write(phase,abi,parent,**kwargs);trial.install_projects.reset_mock();trial.build.reset_mock()
    with self.assertRaisesRegex(ValueError,error):trial.main()
    trial.install_projects.assert_not_called();trial.build.assert_not_called()
    write(phase,abi,parent)
 def test_optional_core_seed_rejects_incompatible_common_before_any_install(self):
  import os,zipfile
  from contextlib import ExitStack,redirect_stdout
  from io import StringIO
  ident=dict(repo="1",run="2",attempt="1",commit="c",tree="t",package_identity="p",
             runtime={"bin/lean":"lean-hash"},version="v",
             abi={"native_tools":{"ar":"a"*64,"as":"b"*64,"ld":"c"*64}})
  other=copy.deepcopy(ident);other['abi']['native_tools']={'ar':'d'*64,'as':'e'*64,'ld':'f'*64}
  plan={'groups':{'common':['Shared'],'left':['Left'],'right':['Right']},
        'graph':{'Shared':[],'Left':['Shared'],'Right':['Shared']}}
  with tempfile.TemporaryDirectory() as td,patch.dict(os.environ,ImageOS='ubuntu26',ImageVersion='20261214.36.1'),ExitStack() as stack:
   root=P(td);(root/'.lake').mkdir()
   paths={phase:root/(phase+'.zip') for phase in plan['groups']}
   def write(phase,abi,producer=None,corrupt=False,malformed=False):
    pieces={'project/lib/lean/'+plan['groups'][phase][0]+suffix:b'actual piece' for suffix in ('.olean','.olean.hash','.trace')}
    rows={q:{'size':len(data),'sha':trial.sha(data)} for q,data in pieces.items()}
    if corrupt:rows[next(iter(rows))]['sha']='0'*64
    if malformed:rows[next(iter(rows))]['sha']='bad'
    rec={'identity':abi,'phase':phase,'plan':plan,'runner_image':'fixture','files':rows,'producer_sha':producer}
    with zipfile.ZipFile(paths[phase],'w') as z:
     z.writestr('receipt.json',json.dumps(rec))
     for q,data in pieces.items():z.writestr(q,data)
   write('common',other);parent=trial.digest(paths['common']);write('left',ident,parent);write('right',other,parent)
   stack.enter_context(patch.object(trial,'ROOT',root))
   stack.enter_context(patch.object(trial.sys,'argv',['partition_trial.py','assemble',*(str(paths[p]) for p in ('common','left','right')),'--optional-core-seed']))
   for name,options in (('identity',{'return_value':ident}),('resolve_packages',{}),('validate_plan',{}),
     ('discover',{'return_value':plan}),('package_targets',{'return_value':[]}),('install_packages',{}),
     ('install_projects',{}),('complete_restored_targets',{}),('verify_restored_projects',{}),
     ('complete_local_partition',{}),('build',{})):
    stack.enter_context(patch.object(trial,name,**options))
   original=zipfile.ZipFile.open;accessed=[]
   def record(z,name,*a,**kw):
    accessed.append((P(z.filename).name,name));return original(z,name,*a,**kw)
   out=StringIO()
   with patch.object(zipfile.ZipFile,'open',record),redirect_stdout(out),self.assertRaisesRegex(trial.PartitionABIIncompatible,'optional Core seed rejected'):
    trial.main()
   self.assertNotIn('PARTITION SEED VERIFIED',out.getvalue())
   for phase in ('common','right'):
    self.assertEqual([name for f,name in accessed if f==phase+'.zip'],['receipt.json'])
   trial.discover.assert_called_once();self.assertEqual(trial.identity.call_count,2)
   for name in ('install_packages','install_projects','complete_restored_targets','complete_local_partition','build'):
    getattr(trial,name).assert_not_called()
   # Even when optional, a corrupt compatible child or malformed/foreign
   # envelope remains its genuine error, not the narrow verified ABI outcome.
   for phase,abi,kwargs,error in (
    ('left',ident,{'corrupt':True},'artifact digest mismatch'),
    ('right',other,{'malformed':True},'invalid artifact receipt'),
    ('right',{**other,'commit':'foreign'}, {},'cross-run/source/runtime receipt')):
    write(phase,abi,parent,**kwargs)
    with self.assertRaisesRegex(ValueError,error):trial.main()
    trial.install_projects.assert_not_called();trial.build.assert_not_called()
    write(phase,abi,parent)
    if phase=='right':write('right',other,parent)
   write('right',other,'wrong parent')
   with self.assertRaisesRegex(ValueError,'different dependency plan/producer'):trial.main()
   write('right',other,parent)
   trial.discover.return_value={}
   with self.assertRaisesRegex(ValueError,'different actual local partition plan'):trial.main()
   trial.discover.return_value=plan
   trial.identity.side_effect=[ident,{**ident,'commit':'changed'}]
   with self.assertRaisesRegex(ValueError,'source runtime changed'):trial.main()
   trial.identity.side_effect=None
   # A compatible common still follows the original mixed-ABI completion.
   write('common',ident);parent=trial.digest(paths['common']);write('left',ident,parent);write('right',other,parent)
   trial.main()
   self.assertEqual([c.args[1]['phase'] for c in trial.install_projects.call_args_list],['common','left'])
   self.assertEqual([c.args[0] for c in trial.build.call_args_list],[['Right'],['Left','Right','Shared']])
   self.assertTrue(trial.build.call_args_list[-1].kwargs['stock'])
   trial.complete_local_partition.assert_not_called()

 def test_mixed_abi_rebuild_cannot_hide_plan_or_output_failure(self):
  plan={'groups':{'common':['Shared'],'left':['Left'],'right':['Right']},
        'graph':{'Shared':[],'Left':['Shared'],'Right':['Shared']}}
  common={'plan':plan,'phase':'common'};left={'plan':plan,'phase':'left'};right={'plan':plan,'phase':'right'}
  parts=[(P('left'),left,True),(P('right'),right,False)]
  with patch.object(trial,'discover',return_value={}) as discover,patch.object(trial,'install_projects') as install,patch.object(trial,'install_packages') as packages:
   with self.assertRaisesRegex(ValueError,'different actual local partition plan'):trial.assemble_partition(P('stage'),common,True,parts)
   install.assert_not_called();packages.assert_not_called()
  with patch.object(trial,'discover',return_value=plan),patch.object(trial,'install_projects'),patch.object(trial,'install_packages'),patch.object(trial,'package_targets',return_value=[]),patch.object(trial,'complete_restored_targets'),patch.object(trial,'build') as build,patch.object(trial,'verify_restored_projects',side_effect=ValueError('left build output changed')):
   with self.assertRaisesRegex(ValueError,'left build output changed'):trial.assemble_partition(P('stage'),common,True,parts)
   self.assertTrue(build.call_args_list[-1].kwargs['stock'])
 def test_partition_receive_cannot_fallback_on_unvalidated_identity(self):
  with patch.object(trial,'read_packet',side_effect=trial.PartitionABIIncompatible('raw')):
   with self.assertRaises(trial.PartitionABIIncompatible):trial.receive_partition(P('p'),{},'common',P('s'))
  with patch.object(trial,'read_packet',side_effect=ValueError('wrong source')):
   with self.assertRaisesRegex(ValueError,'wrong source'):trial.receive_partition(P('p'),{},'common',P('s'))
 def test_abi_local_seed_uses_exact_plan_and_no_package_restore(self):
  from contextlib import ExitStack
  native=national.trial;root=native.ROOT
  plan={"groups":{"common":["Example"]},"warm_targets":["Example"]}
  with tempfile.TemporaryDirectory() as td:
   work=P(td);(work/".lake").mkdir()
   with ExitStack() as stack:
    mocks={}
    for obj,name,kwargs in (
      (national,"full_identity",{"return_value":{"fixture":"identity"}}),
      (native,"resolve_packages",{}),
      (native,"read_packet",{"side_effect":native.PartitionABIIncompatible("incompatible")}),
      (native,"install_packages",{}),(native,"install_projects",{}),
      (native,"git",{"return_value":b"Example.lean\x00"}),
      (national.ci,"planned_warm_targets",{"return_value":["Example"]}),
      (national.ci,"prepare_regressions",{}),
      (national.ci,"query_module_import_closures",{"return_value":{"Example":[]}}),
      (native,"build",{})):
     mocks[name]=stack.enter_context(patch.object(obj,name,**kwargs))
    national.install_seed(plan,work/"packet.zip",work)
    mocks["install_packages"].assert_not_called();mocks["install_projects"].assert_not_called()
    mocks["prepare_regressions"].assert_called_once_with(work,["Example"])
    self.assertEqual([c.kwargs for c in mocks["build"].call_args_list],
                     [{"stock":True,"label":"national-abi-local-warm"},{"stock":True,"label":"national-abi-local-stock"}])
    self.assertEqual(native.ROOT,root)
    mocks["prepare_regressions"].reset_mock()
    mocks["read_packet"].side_effect=ValueError("wrong source")
    with self.assertRaisesRegex(ValueError,"wrong source"):national.install_seed(plan,work/"packet.zip",work)
    mocks["prepare_regressions"].assert_not_called()
    mocks["read_packet"].side_effect=native.PartitionABIIncompatible("incompatible")
    mocks["planned_warm_targets"].return_value=["Wrong"]
    with self.assertRaisesRegex(ValueError,"different actual warm target plan"):national.install_seed(plan,work/"packet.zip",work)
    mocks["prepare_regressions"].assert_not_called()
    self.assertEqual(native.ROOT,root)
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
 def test_received_seed_completes_only_actual_stale_then_stock(self):
  # Test double for the unavailable Lean only. Real recovery scheduler,
  # ordinary argv construction and mandatory final stock remain exercised.
  native = national.trial
  probe = ["lake","--no-build","--no-cache","--rehash","build","+Example:olean"]
  ordinary = ["lake","--no-cache","build","+Example:olean"]
  stock = ["lake","--no-build","--no-cache","build","+Example:olean"]
  with patch.object(native,"wait_admission"), patch.object(resources,"wait_admission"):
   for states, expected in (([3,0,0],[probe,ordinary,stock]),([0,0],[probe,stock])):
    with patch.object(native,"run",side_effect=states) as run:
     national.complete_received(["Example"])
     self.assertEqual([call.args[0] for call in run.call_args_list],expected)
     self.assertEqual(run.call_args_list[0].kwargs["allow_stale"],True)
     self.assertNotIn("allow_stale",run.call_args_list[-1].kwargs)
   for states,expected in (([1],[probe]),([3,1],[probe,ordinary]),([3,0,3],[probe,ordinary,stock])):
    with patch.object(native,"run",side_effect=states) as run:
     with self.assertRaises(RuntimeError):
      national.complete_received(["Example"])
     self.assertEqual([call.args[0] for call in run.call_args_list],expected)
 def test_install_seed_restores_original_roots_even_on_completion_failure(self):
  from contextlib import ExitStack
  native = national.trial
  root, verification_root = native.ROOT, native.verify.ROOT
  plan = {"groups":{"common":["Example"]},"warm_targets":["Example"]}
  rec = {"plan":plan,"files":{"project/lib/lean/Example.olean":{"sha":"known"}}}
  with tempfile.TemporaryDirectory() as folder:
   work = P(folder)
   (work/".lake").mkdir()
   for fails in (False,True):
    with ExitStack() as stack:
     for obj,name,kwargs in (
         (national,"full_identity",{"return_value":{"fixture":"identity"}}),
         (native,"resolve_packages",{}),
         (native,"read_packet",{"return_value":rec}),
         (native,"install_packages",{}),(native,"install_projects",{}),
         (native,"project_rows",{"return_value":{"project/lib/lean/Example.olean":work/"fixture"}}),
         (native,"digest",{"return_value":"known"}),
         (national.ci,"planned_warm_targets",{"return_value":plan["warm_targets"]})):
      stack.enter_context(patch.object(obj,name,**kwargs))
     def complete(modules):
      self.assertEqual(native.ROOT,work)
      self.assertEqual(modules,["Example"])
      if fails:raise RuntimeError("actual completion failed")
     completion=stack.enter_context(patch.object(national,"complete_received",side_effect=complete))
     if fails:
      with self.assertRaisesRegex(RuntimeError,"actual completion failed"):
       national.install_seed(plan,work/"packet.zip",work)
     else:
      national.install_seed(plan,work/"packet.zip",work)
     completion.assert_called_once_with(["Example"])
    self.assertEqual(native.ROOT,root)
    self.assertEqual(native.verify.ROOT,verification_root)
 def test_no_native_packet_payloads(self):
  actual=trial.allowed("Example").union(trial.pkg.artifact_names("Example"))
  self.assertIn("lib/lean/Example.olean",actual)
  self.assertIn("ir/Example.c",actual)
  for name in ("Example.o","Example.c.o","Example.so","Example.a","Example.dll","Example.exe","Example.dynlib"):
   self.assertFalse(any(p.endswith("/"+name) for p in actual),name)

 def test_replacement_common_actual_archive_chain(self):
  import os,zipfile
  from contextlib import ExitStack
  ident=dict(repo="1",run="2",attempt="1",commit="c",tree="t",package_identity="p",
             runtime={"bin/lean":"lean-hash"},version="v",
             abi={"native_tools":{"ar":"a"*64,"as":"b"*64,"ld":"c"*64}})
  other=copy.deepcopy(ident);other['abi']['native_tools']={'ar':'d'*64,'as':'e'*64,'ld':'f'*64}
  plan={'groups':{'common':['Shared'],'left':['Left'],'right':['Right']},
        'graph':{'Shared':[],'Left':['Shared'],'Right':['Shared']}}
  with tempfile.TemporaryDirectory() as td,patch.dict(os.environ,ImageOS='ubuntu26',ImageVersion='20261214.36.1'),ExitStack() as stack:
   root=P(td);(root/'.lake').mkdir()
   paths={name:root/(name+'.zip') for name in ('common','left','right','left-common','right-common')}
   def write(name,abi,origin=None,parent=None,contents=b'local artifact'):
    phase=name.split('-')[-1]; rows={}
    for suffix in ('.olean','.olean.hash','.trace'):
     q=root/(name+suffix);q.write_bytes(contents+suffix.encode())
     rows['project/lib/lean/'+plan['groups'][phase][0]+suffix]=q
    if paths[name].exists():paths[name].unlink()
    trial.packet(paths[name],abi,phase,plan,rows,origin,parent)
   with patch.dict(os.environ,ImageVersion='20261220.41.1'):
    write('common',other,contents=b'original incompatible artifact')
   origin=trial.digest(paths['common'])
   write('left-common',ident,origin,contents=b'actual left common')
   paths['right-common'].write_bytes(paths['left-common'].read_bytes())
   left=trial.digest(paths['left-common'])
   write('left',ident,origin,left);write('right',ident,origin,left)
   stack.enter_context(patch.object(trial,'ROOT',root))
   argv=['partition_trial.py','assemble',*(str(paths[p]) for p in ('common','left','right')),
         '--optional-core-seed','--left-common',str(paths['left-common']),'--right-common',str(paths['right-common'])]
   stack.enter_context(patch.object(trial.sys,'argv',argv))
   for name,options in (('identity',{'return_value':ident}),('resolve_packages',{}),('validate_plan',{}),
     ('discover',{'return_value':plan}),('package_targets',{'return_value':[]}),('install_packages',{}),
     ('install_projects',{}),('complete_restored_targets',{}),('verify_restored_projects',{}),('build',{})):
    stack.enter_context(patch.object(trial,name,**options))
   trial.main()
   self.assertEqual(trial.install_packages.call_args.args[0].name,'left-common')
   self.assertEqual([c.args[1]['phase'] for c in trial.install_projects.call_args_list],['common','left','right'])
   self.assertEqual(trial.complete_restored_targets.call_args.args[0],['Left','Right','Shared'])
   trial.build.assert_not_called()
   # The same ABI and plan are insufficient when actual parent archives differ.
   write('right-common',ident,origin,contents=b'independently rebuilt other common')
   right=trial.digest(paths['right-common']);self.assertNotEqual(left,right)
   write('right',ident,origin,right)
   def reset():
    for name in ('install_packages','install_projects','complete_restored_targets','build','verify_restored_projects'):
     getattr(trial,name).reset_mock()
   reset();trial.main()
   self.assertEqual([c.args[1]['phase'] for c in trial.install_projects.call_args_list],['common','left'])
   self.assertEqual([c.args[0] for c in trial.build.call_args_list],[['Right'],['Left','Right','Shared']])
   self.assertTrue(trial.build.call_args_list[-1].kwargs['stock'])
   # A claimed parent digest that points at another actual archive is rejected;
   # it is not enough to set the string to an already compatible parent.
   write('right',ident,origin,left);reset()
   with self.assertRaisesRegex(ValueError,'different actual replacement parent'):trial.main()
   trial.install_projects.assert_not_called();trial.build.assert_not_called()
   # A missing replacement is not permission to borrow its sibling's parent.
   argv[-2:]=[];reset();trial.main()
   self.assertEqual([c.args[1]['phase'] for c in trial.install_projects.call_args_list],['common','left'])
   self.assertTrue(trial.build.call_args_list[-1].kwargs['stock'])
   argv.extend(['--right-common',str(paths['right-common'])])
   write('right',ident,origin,right)
   # Corrupt the actual archive bytes, retaining the producer receipt.
   with zipfile.ZipFile(paths['right-common']) as z:
    entries={q:z.read(q) for q in z.namelist()}
   q=next(q for q in entries if q.endswith('.olean'));entries[q]=b'x'*len(entries[q])
   paths['right-common'].unlink()
   with zipfile.ZipFile(paths['right-common'],'w') as z:
    for name,value in entries.items():z.writestr(name,value)
   reset()
   with self.assertRaisesRegex(ValueError,'artifact digest mismatch'):trial.main()
   trial.install_projects.assert_not_called();trial.build.assert_not_called()
   # Even a perfectly hashed actual replacement from a foreign run is rejected.
   write('right-common',{**ident,'run':'foreign'},origin)
   write('right',ident,origin,trial.digest(paths['right-common']))
   reset()
   with self.assertRaisesRegex(ValueError,'cross-run/source/runtime receipt'):trial.main()
   trial.install_projects.assert_not_called();trial.build.assert_not_called()

 def test_recovered_parent_completes_local_package_before_project_install(self):
  from contextlib import ExitStack
  plan={'groups':{'common':['Shared'],'left':['Left'],'right':['Right']},
        'graph':{'Shared':[],'Left':['Shared'],'Right':['Shared']}}
  ident={'commit':'exact-reviewed-source'}
  common={'phase':'common','plan':plan,'identity':ident}
  left={'phase':'left'};right={'phase':'right'}
  stage=P('isolated');replacement=stage/'left-common'
  parts=[(stage/'left',left,True),(stage/'right',right,False)]
  events=[]
  with ExitStack() as stack:
   for name,side_effect in (
    ('install_packages',lambda s,r:events.append(('package-install',s,r['phase']))),
    ('package_targets',lambda p:['UnicodeRoot']),
    ('identity',lambda:ident),
    ('install_projects',lambda s,r:events.append(('project-install',s,r['phase']))),
    ('complete_restored_targets',lambda modules,receipts:events.append(('ordinary-stock',modules,[r['phase'] for r in receipts]))),
    ('build',lambda modules,**kw:events.append(('build',modules,kw.get('stock',False)))),
    ('verify_restored_projects',lambda r:events.append(('exact-byte-check',r['phase'])))):
    stack.enter_context(patch.object(trial,name,side_effect=side_effect))
   trial.assemble_partition(stage,common,True,parts,common_stage=replacement,plan_checked=True)
   self.assertEqual(events,[
    ('package-install',replacement,'common'),
    ('ordinary-stock',['UnicodeRoot'],[]),
    ('project-install',replacement,'common'),
    ('project-install',stage/'left','left'),
    ('ordinary-stock',['Left','Shared','UnicodeRoot'],['common','left']),
    ('build',['Right'],False),
    ('build',['Left','Right','Shared','UnicodeRoot'],True),
    ('exact-byte-check','common'),('exact-byte-check','left')])
   self.assertEqual(trial.package_targets.call_count,2)
   # A failed external ordinary or stock check must never import project files.
   events.clear();trial.install_projects.reset_mock()
   trial.complete_restored_targets.side_effect=RuntimeError('actual package proof failure')
   with self.assertRaisesRegex(RuntimeError,'actual package proof failure'):
    trial.assemble_partition(stage,common,True,parts,common_stage=replacement,plan_checked=True)
   trial.install_projects.assert_not_called()
   # Even a successful ordinary package step cannot hide a changed pinned
   # source/ABI identity, or a changed actual locked-package root inventory.
   trial.complete_restored_targets.side_effect=lambda *a:None
   trial.identity.side_effect=lambda:{'commit':'changed'}
   with self.assertRaisesRegex(ValueError,'source runtime changed'):
    trial.assemble_partition(stage,common,True,parts,common_stage=replacement,plan_checked=True)
   trial.install_projects.assert_not_called()
   trial.identity.side_effect=lambda:ident
   trial.package_targets.side_effect=[['UnicodeRoot'],['ForeignRoot']]
   with self.assertRaisesRegex(ValueError,'source runtime changed'):
    trial.assemble_partition(stage,common,True,parts,common_stage=replacement,plan_checked=True)
   trial.install_projects.assert_not_called()

 def test_project_byte_drift_logs_actual_hashes_without_admitting_any_kind(self):
  from contextlib import redirect_stdout
  from io import StringIO
  with tempfile.TemporaryDirectory() as td:
   root=P(td)
   names=['project/lib/lean/Shared.olean','project/lib/lean/Shared.trace']
   files={}
   for name in names:
    file=root/P(name).name;file.write_bytes(b'actual producer '+name.encode());files[name]=file
   source=root/'Shared.lean';original=b'def sample := 1\n';source.write_bytes(original)
   rec={'phase':'common','plan':{'groups':{'common':['Shared']}},
        'identity':{'commit':'a'*40},'files':{name:{'sha':trial.digest(file)} for name,file in files.items()}}
   for name in names:
    file=files[name];old=file.read_bytes();file.write_bytes(b'changed actual bytes')
    actual=trial.digest(file);out=StringIO()
    with patch.object(trial,'ROOT',root),patch.object(trial,'git',return_value=original) as git,patch.object(trial,'project_rows',return_value=files),redirect_stdout(out):
     with self.assertRaisesRegex(ValueError,'common build output changed'):trial.verify_restored_projects(rec)
    git.assert_called_once_with('show','a'*40+':Shared.lean')
    log=json.loads(out.getvalue().split('Partition restored project byte drift ',1)[1])
    expected_kind='lake-metadata' if name.endswith('.trace') else 'compiler-artifact'
    self.assertEqual(log['counts'],{expected_kind:1})
    self.assertEqual(log['differences'],[dict(path=name,kind=expected_kind,
                        expected=rec['files'][name]['sha'],actual=actual,module='Shared',source='Shared.lean',
                        source_expected=trial.sha(original),source_actual=trial.sha(original))])
    self.assertEqual(log['omitted'],0);file.write_bytes(old)
   with patch.object(trial,'project_rows',return_value=files):trial.verify_restored_projects(rec)

if __name__=='__main__':unittest.main()
