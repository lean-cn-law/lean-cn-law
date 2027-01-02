"""Real formal smoke controls, private disposable Lake environment."""
from pathlib import Path as P
import hashlib, importlib.util, json, os, subprocess as sp, sys, tempfile
def require(flag,msg):
    if not flag:raise RuntimeError(msg)
def main():
    require(os.name=='posix' and os.environ.get('LEAN_PATH'),'run inside disposable Lake env')
    spec=importlib.util.spec_from_file_location('shim',P(__file__).with_name('compiler.py'))
    shim=importlib.util.module_from_spec(spec);spec.loader.exec_module(shim)
    with tempfile.TemporaryDirectory(prefix='header-native-controls-') as d:
        t=P(d).resolve()
        env=dict(os.environ,LEAN_PATH=str(t)+os.pathsep+os.environ['LEAN_PATH'],LEAN_NUM_THREADS='1',STATIC_JOB=str(t))
        def write(name,text):
            p=t/(name+'.lean');p.write_text(text,encoding='utf8');return p
        def lean(name,*flags,ok=True):
            args=['lean','-j1','--root='+str(t),*flags,str(t/(name+'.lean'))]
            proc=sp.run(args,env=env,cwd=t,capture_output=True)
            if (proc.returncode==0)!=ok:
                sys.stdout.buffer.write(proc.stdout);sys.stderr.buffer.write(proc.stderr)
                raise RuntimeError('unexpected formal result '+name)
            return proc
        def build(name,*flags):return lean(name,'-o',str(t/(name+'.olean')),*flags)
        # A separate synthetic jurisdiction, no Constitution or location-specific
        # eligibility: exact native static syntax, independent typed registry.
        write('IndependentRegistry','''import CnLaw.Kernel.Syntax.Source.EditionRegistry
namespace IndependentHeaderLaw
open CnLaw
edition_family for registered "fixture-header-independent" titled "Independent header fixture" where
  enacted ("2020-01-01", 20200101)
end IndependentHeaderLaw
''')
        build('IndependentRegistry')
        source='''import CnLaw.Kernel.Syntax.Article
import IndependentRegistry
namespace IndependentHeaderLaw
open CnLaw CnLaw.Syntax CnLaw.Objects
formalized_article single retained_from .enacted2020 where
  | S predication source 1 "1"
    | NOUN "A" .nsubj => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "V" => model action : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Action." }
      | NOUN "B" .obj => model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }
end IndependentHeaderLaw
'''
        write('NewArticle',source);write('LegacyMixed',source+'\ndef unrelated : Nat := 7\n')
        (t/'files').write_text(str(t/'NewArticle.lean')+'\n'+str(t/'LegacyMixed.lean')+'\n')
        write('DetectControl','import CnLawTools.HeaderCache.Detect\nopen Lean Elab Command\nrun_cmd CnLawTools.HeaderCache.detect\n')
        lean('DetectControl')
        chosen=json.loads((t/'selected.json').read_bytes())
        require([x['path'] for x in chosen]==[str(t/'NewArticle.lean')],'native independent positive or legacy fallback failed')
        # Genuine original Shell query in the already prepared same Lake
        # environment: qualification compares it with the actual detector.
        receipt=json.loads((t/'compiler.json').read_bytes())
        prefix=P(sp.check_output(['lean','--print-prefix'],env=env,cwd=t,text=True).strip()).resolve(strict=True)
        require(P(receipt['prefix']).resolve(strict=True)==prefix and
                P(receipt['executable']).resolve(strict=True)==(prefix/'bin/lean').resolve(strict=True),
                'native detector reported a different compiler installation')
        build('NewArticle')
        build('LegacyMixed')
        write('CheckIndependent','import NewArticle\n#guard IndependentHeaderLaw.single.sentences.length == 1\n')
        lean('CheckIndependent')
        # Same direct header, altered transitive dependency. Save local header,
        # mutate and recompile only synthetic data, refuse before unsafe load.
        write('Transitive','def transitiveValue : Nat := 1\n');build('Transitive')
        write('Direct','import Transitive\ndef forwarded : Nat := transitiveValue\n');build('Direct')
        write('Consumer','import Direct\nexample : forwarded = 1 := rfl\n')
        snap=t/'header.snap';dep=t/'header.snap.deps'
        lean('Consumer','--incr-header-save='+str(snap))
        require(snap.is_file() and dep.is_file(),'no native snapshot control')
        shim.key='fixture';shim.policy={'job':'private-fixture'};shim.snap=snap;shim.dep=dep
        paths={P(p).resolve(strict=True) for row in json.loads(dep.read_bytes()) for p in row.values() if p}
        seal=dict(job='private-fixture',key='fixture',files={str(x):shim.bind(x) for x in (snap,dep)},
                  imports={str(x):shim.bind(x) for x in paths})
        require(shim.verify_header(seal)==seal and (t/'Transitive.olean').resolve() in paths,'transitive region not bound')
        write('Transitive','def transitiveValue : Nat := 2\n');build('Transitive');build('Direct')
        try:shim.verify_header(seal)
        except RuntimeError:pass
        else:raise RuntimeError('stale transitive snapshot accepted')
        lean('Consumer',ok=False)
        write('Consumer','import Direct\nexample : forwarded = 2 := rfl\n')
        lean('Consumer')
        print('Actual native independent author/ordinary legacy fallback and changed transitive proof controls passed',flush=True)
if __name__=='__main__':main()
