"""Test the real static timeline without manufacturing legal archive content."""
from datetime import date, timedelta
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from threading import Thread
import unittest

from test_cross_review_browser import browser_path
from verification import ci_scope

ROOT = Path(__file__).resolve().parents[2]
SITE = ROOT / "site"


class LawReviewBrowserTests(unittest.TestCase):
    def chrome(self):
        if ci_scope.browser_tests_skipped():
            self.skipTest("statute-only change: headless browser probes skipped")
        chrome = browser_path()
        mac = Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
        if not chrome and mac.is_file():
            chrome = str(mac)
        if not chrome:
            self.skipTest("Chrome or Chromium unavailable")
        return chrome

    def test_virtualized_timeline(self):
        chrome=self.chrome()
        # A deliberately nonlegal test catalogue. Only requested documents are
        # returned; no large collection of sentence/tree files is materialized.
        versions = [{"edition": f"v{i}", "effective": (date(1900, 1, 1)+timedelta(days=i)).isoformat(),
                     "precision": "date", "file": f"v{i}.json", "articles": 1}
                    for i in range(1000)]
        requests = []
        probe = """
<script>
window.addEventListener('load', async () => {
  const check=(ok,message)=>{if(!ok)throw Error(message)};
  const wait=async(i)=>{
    for(let n=0;n<250;n++){
      const b=document.querySelector('.timeline-track [aria-current=true]');
      if(b?.dataset.edition==='v'+i && document.querySelector('#source-quote,.article')){
        await new Promise(r=>setTimeout(r,40));
        const r=b.getBoundingClientRect(),t=b.parentElement.getBoundingClientRect();
        check(document.querySelectorAll('.timeline-track button').length===7,'window');
        check(r.left>=t.left-1&&r.right<=t.right+1,'selected marker visibility');
        check(document.documentElement.scrollWidth<=innerWidth,'horizontal overflow');
        return b;
      }
      await new Promise(r=>setTimeout(r,12));
    }
    throw Error('selected version not rendered: '+i);
  };
  try{
    let b=await wait(500);check(document.querySelector('#main .notice')?.textContent.includes('不一致'),'wrong equal-text source accepted');check(!document.querySelector('#show-tree'),'wrong source tree exposed');b.focus();
    b.dispatchEvent(new KeyboardEvent('keydown',{key:'ArrowRight',bubbles:true}));
    b=await wait(501);check(document.activeElement===b,'keyboard focus lost');check(location.hash.includes('view=read')&&!new URLSearchParams(location.hash.slice(1)).has('s'),'version switch carried stale sentence');
    location.hash='law=fixture&edition=v501&article=1&p=1&s=1&view=review';
    for(let n=0;n<250&&!document.querySelector('#tree-panel .tree-row');n++)await new Promise(r=>setTimeout(r,12));
    check(document.querySelectorAll('#tree-panel .tree-row').length===2,'initial tree not first layer');
    check(document.getElementById('inspector').hidden,'default inspector not hidden');
    check(!document.getElementById('competition-details')&&!document.getElementById('norm-details'),'empty cards rendered');
    check(!document.getElementById('facts-details')&&!document.querySelector('#term-list button'),'duplicate or eager node index');
    document.querySelector('#term-details > summary').click();
    for(let n=0;n<100&&!document.querySelector('#term-list button');n++)await new Promise(r=>setTimeout(r,10));
    check(document.querySelectorAll('#term-list button').length===2,'same-span parent/child not independently indexed');
    for (const [key,expected] of [['','Fixture parent'],['0','Fixture child']]) {
      const item=document.querySelector('#term-list [data-term="'+key+'"]');
      check(!!item,'missing exact node entry');item.focus();item.click();
      check(document.querySelectorAll('#inspector .fact').length===1&&document.querySelector('#inspector .fact').textContent===expected,'wrong exact node facts');
      document.dispatchEvent(new KeyboardEvent('keydown',{key:'Escape',bubbles:true}));
      check(document.activeElement===item,'index focus or DOM lost');
    }

    let node=document.querySelector('#tree-panel [data-node="0"]');node.click();
    check(!document.getElementById('inspector').hidden&&document.activeElement.id==='drawer-close','node panel focus');
    document.dispatchEvent(new KeyboardEvent('keydown',{key:'Escape',bubbles:true}));
    check(document.getElementById('inspector').hidden&&document.activeElement.dataset.node==='0','node close/restored focus');
    document.getElementById('tree-toggle').click();check(!document.querySelector('#tree-panel .tree-row'),'tree did not collapse');
    document.getElementById('tree-toggle').click();check(document.querySelectorAll('#tree-panel .tree-row').length===2,'tree did not reopen');
    b=await wait(501);

    b.dispatchEvent(new KeyboardEvent('keydown',{key:'End',bubbles:true}));b=await wait(999);
    b.dispatchEvent(new KeyboardEvent('keydown',{key:'Home',bubbles:true}));await wait(0);
    document.getElementById('jump-date').value=__DATE__;
    document.getElementById('datejump').dispatchEvent(new Event('submit',{bubbles:true,cancelable:true}));
    await wait(777);
    document.getElementById('older').click();await wait(776);
    const reviewLink=document.getElementById('review-link');
    document.querySelector('#article-2 h3 a').click();
    for(let n=0;n<250&&(!location.hash.includes('article=2')||!document.querySelector('#article-2 .unresolved-block')||reviewLink.hasAttribute('href'));n++)await new Promise(r=>setTimeout(r,12));
    check(location.hash.includes('article=2')&&document.querySelector('#article-2 .unresolved-block')?.textContent.includes('Unsegmented test block.'),'unresolved source not preserved');
    check(!reviewLink.hasAttribute('href')&&reviewLink.getAttribute('aria-disabled')==='true','unresolved article has active sentence review');
    const savedHash=location.hash;reviewLink.click();await new Promise(r=>setTimeout(r,40));
    check(location.hash===savedHash&&!document.querySelector('.source-unavailable'),'disabled review left original text');
    document.querySelector('#article-3 .sentence-link').click();
    for(let n=0;n<250&&document.querySelector('#quote-text')?.textContent!=='Source only.';n++)await new Promise(r=>setTimeout(r,12));
    check(document.querySelector('#quote-text')?.textContent==='Source only.'&&document.querySelector('#pane')?.textContent.includes('仅有独立原文'),'verified sentence without semantic packet not reviewable');
    check(reviewLink.hasAttribute('href')&&reviewLink.getAttribute('aria-disabled')===null,'valid source review remained disabled');
    document.body.dataset.qa='pass';
  }catch(e){document.body.dataset.qa=e.message;}
});
</script>
""".replace("__DATE__", json.dumps(versions[777]["effective"]))
        html = (SITE / "law-review.html").read_text("utf8").replace("</body>", probe+"</body>")
        class Handler(SimpleHTTPRequestHandler):
            def log_message(self, *_):
                pass
            def do_GET(self):
                if self.path == "/probe.html":
                    raw = html.encode("utf8")
                    self.send_response(200); self.send_header("Content-Type", "text/html; charset=utf-8")
                    self.end_headers(); self.wfile.write(raw); return
                if self.path == "/law-review-data/index.json":
                    data = dict(schema=1, revision="test-fixture", laws=[dict(law="fixture", title="Nonlegal test", versions=versions)])
                elif self.path == "/law-review-data/wrong.json":
                    # Same quotation and law/edition, but another sentence path.
                    # This is intentionally invalid test metadata, not a model.
                    data=dict(current=True,revision="test-fixture",source=dict(registration="registered",
                        law="fixture",edition="v500",articleKey="1",quotation="Test sentence.",
                        position=dict(articleKey="1",path=[1,2],sha256="test")))
                elif self.path == "/law-review-data/valid.json":
                    # Nonlegal typed test fixture, not a legal model or approval.
                    data=dict(current=True,revision="test-fixture",source=dict(registration="registered",
                        law="fixture",edition="v501",articleKey="1",quotation="Test sentence.",identity="fixture",
                        position=dict(articleKey="1",path=[1,1],sha256="test")),facts=[dict(path=[],kind="syntacticCategory",text="Fixture parent"),dict(path=[0],kind="dependency",text="Fixture child")],
                        tree=dict(nodeId=1,first=0,stop=14,children=[dict(nodeId=2,first=0,stop=14,text="Test sentence.")]))
                elif m := re.fullmatch(r"/law-review-data/v(\d+)\.json", self.path):
                    i = int(m[1]); requests.append(i); v = versions[i]
                    data = dict(law="fixture", title="Nonlegal test", edition=v["edition"], effective=v["effective"],
                                source="test", sha256="test", articles=[dict(article="1", label="Test", chapter="Test",
                                paragraphs=[dict(address="1", sentences=["Test sentence."])])])
                    if i==776:
                        data["articles"].extend([
                            dict(article="2", label="Unsegmented", chapter="Test",
                                 paragraphs=[dict(address="1", sentences=[], unresolvedText="Unsegmented test block.")]),
                            dict(article="3", label="Source only", chapter="Test",
                                 paragraphs=[dict(address="1", sentences=["Source only."])])])
                    if i==500:data["articles"][0]["reviews"]={"1-1-1":{"current":"wrong.json"}}
                    if i==501:data["articles"][0]["reviews"]={"1-1-1":{"current":"valid.json"}}
                else:
                    return super().do_GET()
                self.send_response(200); self.send_header("Content-Type", "application/json")
                self.end_headers(); self.wfile.write(json.dumps(data).encode())
        server = ThreadingHTTPServer(("127.0.0.1", 0), partial(Handler, directory=SITE))
        thread = Thread(target=server.serve_forever, daemon=True); thread.start()
        try:
            with tempfile.TemporaryDirectory() as tmp:
                url = f"http://127.0.0.1:{server.server_port}/probe.html#law=fixture&edition=v500&article=1&p=1&s=1&view=review"
                proc = subprocess.run([chrome, "--headless", "--no-sandbox", "--disable-gpu",
                    f"--user-data-dir={tmp}", "--window-size=390,844", "--virtual-time-budget=12000",
                    "--dump-dom", url], capture_output=True, encoding="utf8", timeout=35, check=True)
            self.assertIn('data-qa="pass"', proc.stdout, proc.stdout[-2000:])
            self.assertEqual(requests, [500, 501, 999, 0, 777, 776])
        finally:
            server.shutdown(); server.server_close(); thread.join()

    def test_exact_historical_sentence_and_whole_law(self):
        chrome=self.chrome()
        from build_law_review import build
        # No handcrafted legal fixture: generate the exact independent archive
        # used by the portal, then exercise the two actual edition addresses.
        probe = """
<script>
window.addEventListener('load',async()=>{
 const check=(ok,message)=>{if(!ok)throw Error(message)};
 const wait=async(f)=>{for(let n=0;n<300;n++){if(f())return;await new Promise(r=>setTimeout(r,15))}throw Error('navigation did not settle')};
 const quote=()=>document.querySelector('#quote-text')?.textContent;
 const alert=()=>document.querySelector('.source-unavailable [role=alert]')?.textContent||'';
 const route=()=>new URLSearchParams(location.hash.slice(1));
 const jump=(edition,a,p,s)=>{
  location.hash=new URLSearchParams({law:'cn_01_001',edition,article:a,p,s,view:'review'})
 };
 try{
  await wait(()=>document.querySelectorAll('.article').length===144);
  check(document.querySelectorAll('.chapter').length===5,'missing real source chapter');
  document.querySelector('#article-143 .sentence-link').click();
  await wait(()=>quote()==='中华人民共和国首都是北京。');
  jump('2018-03-11','1','2','2');
  await wait(()=>quote()==='中国共产党领导是中国特色社会主义最本质的特征。');
  document.getElementById('older').click();
  await wait(()=>route().get('edition')==='2004-03-14'&&document.querySelector('.read-scope'));
  check(route().get('view')==='read'&&!route().has('p')&&!route().has('s')&&!quote(),'old edition inherited new sentence');
  jump('2004-03-14','1','2','2');
  await wait(()=>quote()==='禁止任何组织或者个人破坏社会主义制度。');
  jump('2004-03-14','1','2','3');
  await wait(()=>alert().includes('句子编号'));
  check(!quote(),'missing sentence clamped');
  jump('9999-01-01','1','2','2');
  await wait(()=>alert().includes('登记版次'));
  check(!quote(),'unknown edition defaulted');
  jump('2018-03-11','999','1','1');
  await wait(()=>alert().includes('条号'));
  jump('2018-03-11','1','99','1');
  await wait(()=>alert().includes('款/段'));
  location.hash='law=cn_01_001&edition=2018-03-11&article=1&p=2&view=review';
  await wait(()=>alert().includes('必须明确'));
  check(!quote(),'missing explicit sentence silently chosen');
  document.body.dataset.qa='pass';
 }catch(e){document.body.dataset.qa=e.message;}
});
</script>
"""
        with tempfile.TemporaryDirectory() as tmp:
            stage=Path(tmp)/"site";stage.mkdir()
            build(ROOT,stage)
            (stage/"assets").mkdir()
            for name in ("law-review.js","law-review.css","favicon.svg"):
                shutil.copyfile(SITE/"assets"/name,stage/"assets"/name)
            html=(SITE/"law-review.html").read_text("utf8").replace("</body>",probe+"</body>")
            (stage/"probe.html").write_text(html,"utf8")
            class Handler(SimpleHTTPRequestHandler):
                def log_message(self,*_):pass
            server=ThreadingHTTPServer(("127.0.0.1",0),partial(Handler,directory=stage))
            thread=Thread(target=server.serve_forever,daemon=True);thread.start()
            try:
                url=f"http://127.0.0.1:{server.server_port}/probe.html#law=cn_01_001&edition=2018-03-11&view=read"
                proc=subprocess.run([chrome,"--headless","--no-sandbox","--disable-gpu",
                    f"--user-data-dir={tmp}/profile","--window-size=1440,1000","--virtual-time-budget=20000","--dump-dom",url],
                    capture_output=True,encoding="utf8",timeout=40,check=True)
                self.assertIn('data-qa="pass"',proc.stdout,proc.stdout[-2000:])
            finally:
                server.shutdown();server.server_close();thread.join()


if __name__ == "__main__":
    unittest.main()
