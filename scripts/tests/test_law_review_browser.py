"""Test the real static timeline without manufacturing legal archive content."""
from datetime import date, timedelta
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import re
import subprocess
import tempfile
from threading import Thread
import unittest

from test_cross_review_browser import browser_path
from verification import ci_scope

ROOT = Path(__file__).resolve().parents[2]


class LawReviewBrowserTests(unittest.TestCase):
    def test_virtualized_timeline(self):
        if ci_scope.browser_tests_skipped():
            self.skipTest("statute-only change: headless browser probes skipped")
        chrome = browser_path()
        mac = Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
        if not chrome and mac.is_file():
            chrome = str(mac)
        if not chrome:
            self.skipTest("Chrome or Chromium unavailable")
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
      if(b?.dataset.edition==='v'+i && document.querySelector('#source-quote')){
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
    let b=await wait(500);b.focus();
    b.dispatchEvent(new KeyboardEvent('keydown',{key:'ArrowRight',bubbles:true}));
    b=await wait(501);check(document.activeElement===b,'keyboard focus lost');
    b.dispatchEvent(new KeyboardEvent('keydown',{key:'End',bubbles:true}));b=await wait(999);
    b.dispatchEvent(new KeyboardEvent('keydown',{key:'Home',bubbles:true}));await wait(0);
    document.getElementById('jump-date').value=__DATE__;
    document.getElementById('datejump').dispatchEvent(new Event('submit',{bubbles:true,cancelable:true}));
    await wait(777);
    document.getElementById('older').click();await wait(776);
    document.body.dataset.qa='pass';
  }catch(e){document.body.dataset.qa=e.message;}
});
</script>
""".replace("__DATE__", json.dumps(versions[777]["effective"]))
        html = (ROOT / "site/law-review.html").read_text("utf8").replace("</body>", probe+"</body>")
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
                elif m := re.fullmatch(r"/law-review-data/v(\d+)\.json", self.path):
                    i = int(m[1]); requests.append(i); v = versions[i]
                    data = dict(law="fixture", title="Nonlegal test", edition=v["edition"], effective=v["effective"],
                                source="test", sha256="test", articles=[dict(article="1", label="Test", chapter="Test",
                                paragraphs=[dict(address="1", sentences=["Test sentence."])])])
                else:
                    return super().do_GET()
                self.send_response(200); self.send_header("Content-Type", "application/json")
                self.end_headers(); self.wfile.write(json.dumps(data).encode())
        server = ThreadingHTTPServer(("127.0.0.1", 0), partial(Handler, directory=ROOT/"site"))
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


if __name__ == "__main__":
    unittest.main()
