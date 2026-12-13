"""Browser checks for the cross-review workspace and its portable copy."""
from functools import partial
from hashlib import sha256
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from threading import Thread
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_cross_review as cross


ROOT = Path(__file__).resolve().parents[2]


def browser_path():
    for name in ("google-chrome", "chromium", "chrome"):
        if executable := shutil.which(name):
            return executable
    if os.name == "nt":
        chrome = Path(os.environ.get("ProgramFiles", r"C:\Program Files")) / "Google/Chrome/Application/chrome.exe"
        if chrome.is_file():
            return str(chrome)
    return None


class Handler(SimpleHTTPRequestHandler):
    def log_message(self, format, *args):
        pass


class CrossReviewBrowserTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.browser = browser_path()
        if not cls.browser:
            raise unittest.SkipTest("Chrome or Chromium is unavailable")
        demo = ROOT / "docs/review/cross-review/demo-labor"
        cls.replay_bytes = (demo / "replay.json").read_bytes()
        cls.question_bytes = (demo / "questions.jsonl").read_bytes()
        cls.demo = dict(id="demo-labor", demo=True, sha256=sha256(cls.replay_bytes).hexdigest(),
                        questions=[json.loads(line) for line in (demo / "questions.jsonl").read_text(
                            encoding="utf-8").splitlines()], replay=json.loads(cls.replay_bytes))

    def build_page(self, payload, mock, probe, lang="zh"):
        html = cross.render(ROOT, json.dumps(payload, ensure_ascii=False), lang, portable=True)
        return html.replace('<div id="cross-review">', f'<script>{mock}</script><div id="cross-review">').replace(
            "</body>", f"""<script>
            (async () => {{
              const el = id => document.getElementById(id);
              const check = (condition, message) => {{ if (!condition) throw new Error(message); }};
              const fire = (node, type) => node.dispatchEvent(new Event(type, {{ bubbles: true }}));
              const tick = () => new Promise(resolve => setTimeout(resolve, 30));
              const waitFor = async (condition, message) => {{
                for (let attempt = 0; attempt < 30 && !condition(); attempt++) await tick();
                check(condition(), message);
              }};
              {probe}
              document.body.textContent = "passed";
            }})().catch(error => {{ document.body.textContent = String(error); }});
            </script></body>""")

    def visit(self, directory, url, window="1536,1024"):
        result = subprocess.run([self.browser, "--headless", "--no-sandbox",
                                 "--disable-background-networking", "--disable-component-update", "--disable-extensions",
                                 "--no-first-run", f"--user-data-dir={directory}/profile",
                                 f"--window-size={window}", "--virtual-time-budget=8000", "--dump-dom", url],
                                check=True, capture_output=True, timeout=40)
        status = result.stdout.split(b"<body>", 1)[-1].split(b"</body>", 1)[0].strip()
        self.assertEqual(status[:600].decode(errors="replace"), "passed")

    def test_portable_routes_and_comments(self):
        pair = dict(self.demo["questions"][0], actor="用人单位", sides=[
            dict(label="First provision", quote="<span id='unsafe'>Public provision</span>",
                 matches=[["Parsed condition"]]),
            dict(label="Second provision", quote="The second provision")], issue=0,
            choices={key: key for key in ("duty", "conflict", "unknown")})
        pair_replay = dict(self.demo["replay"], annotations=[
            dict(row, assessment="conflict", objections=[], counterexamples=["Shared counterexample"])
            for row in self.demo["replay"]["annotations"] if row["id"] == pair["id"]
        ])
        pair_batch = dict(self.demo, id="pairs", demo=False, sha256="d" * 64, questions=[pair], replay=pair_replay)
        first, second, third = self.demo["questions"]
        demo_replay = dict(self.demo["replay"], participants=["model-a", "model-c", "model-b"])
        demo = dict(self.demo, replay=demo_replay,
                    questions=[first, second, dict(third, group="references", headline="被引用规定")])
        payload = dict(portable=True, batches=[demo, pair_batch], stale=["obsolete"],
                       source="author/lean-cn-law@" + "a" * 40)
        mock = r"""
            const calls = [];
            window.fetch = async (url, opts) => {
              calls.push([url, opts]);
              throw new Error("Offline");
            };
            Object.defineProperty(navigator, "clipboard", {value: undefined});
            let download;
            URL.createObjectURL = blob => { download = blob; return "blob:local"; };
            const anchorClick = HTMLAnchorElement.prototype.click;
            HTMLAnchorElement.prototype.click = function() {
              if (!this.download) anchorClick.call(this);
            };
            let confirmed = 0;
            window.confirm = () => { confirmed++; return false; };
        """
        probe = r"""
            const data = JSON.parse(el("cross-data").textContent);
            const first = data.batches[0].questions[0];
            const reason = () => el("review-comment-reason");
            const verdict = () => el("review-comment-verdict");
            const fullHash = "#batch=demo-labor&q=" + first.id + "&v=" + data.batches[0].sha256;
            check(calls.length === 0 && location.hash === fullHash, "offline pinned startup");
            check(document.querySelector(".cr-summary").textContent.includes("判断不一致"), "disagreement summary");
            check(!el("review-comment-source"), "no live GitHub link for demo");
            check(document.querySelector(".cr-claim strong").textContent === "待核主张" &&
              document.querySelector(".cr-claim span").textContent === first.headline, "single question shows its claim");
            for (const id of [".review-comment-icon", "#review-comment-copy"]) {
              const bounds = document.querySelector(id + " svg").getBoundingClientRect();
              check(bounds.width >= 18 && bounds.width <= 30, "bounded icon width: " + id);
            }
            check(document.querySelectorAll(".cr-model").length === 3, "three model cards");
            const citation = () => document.querySelector(".cr-citation");
            check(citation().previousElementSibling.matches("blockquote") &&
              citation().querySelector("a").href === "https://lean-cn-law.com/review.html#" + first.id &&
              !citation().querySelector("span"), "citation immediately follows the quoted text and omits unknown dates");
            const compare = el("cr-toggle-comparison");
            compare.click();
            check(!el("cr-comparison").hidden && el("cr-model-list").hidden, "open comparison");
            check(el("cr-compare-select-0").value === "model-a" && el("cr-compare-select-1").value === "model-b",
              "prefer first disagreeing opinion over the adjacent agreeing opinion");
            const model = data.batches[0].replay.annotations.find(row => row.participant === "model-a").model;
            check(el("cr-compare-opinion-0").querySelector("strong").textContent === model, "header shows the underlying model");
            check(getComputedStyle(el("comments")).position === "sticky" &&
              getComputedStyle(el("cr-list-title").parentElement).position === "sticky", "desktop side panels stay visible");
            check(document.querySelector(".cr-summary").textContent.includes("判断不一致"), "retain disagreement summary");
            check(el("cr-compare-fields").querySelectorAll('[role="row"]').length === 10 &&
              el("cr-compare-fields").textContent.includes("—"), "align all fields and display missing entries");
            el("cr-compare-select-0").value = "model-c";
            fire(el("cr-compare-select-0"), "change");
            check(el("cr-compare-select-0").value === "model-c", "choose another opinion");
            el("cr-compare-select-1").value = "model-c";
            fire(el("cr-compare-select-1"), "change");
            check(el("cr-compare-select-0").value === "model-b" && el("cr-compare-select-1").value === "model-c",
              "selecting the other participant swaps columns and keeps distinct opinions");
            const target = el("review-comment-target");
            el("cr-compare-opinion-1").querySelector("button").click();
            check(target.value === "participant:model-c" && document.activeElement === verdict() &&
              verdict().value === "", "compare comment action focuses an unfilled assessment");
            reason().value = "Participant draft";
            fire(reason(), "input");
            el("cr-compare-opinion-0").querySelector("button").click();
            check(target.value === "participant:model-b" && !reason().value, "different opinion has isolated draft");
            compare.click();
            check(el("cr-comparison").hidden && !el("cr-model-list").hidden, "return to expandable model list");
            const modelC = document.querySelector('[data-comment-participant="model-c"]');
            modelC.closest("details").open = true;
            modelC.click();
            check(target.value === "participant:model-c" && reason().value === "Participant draft",
              "comment action in the list restores the participant draft");
            target.value = "question";
            fire(target, "change");
            el("cr-toggle-models").click();
            check(document.querySelectorAll(".cr-model[open]").length === 3, "expand all");
            el("cr-toggle-models").click();
            check(!document.querySelectorAll(".cr-model[open]").length, "collapse all");
            el("cr-filter-split").click();
            check(document.querySelectorAll(".cr-question").length === 1 && el("cr-next").disabled, "disputed filter");
            el("cr-filter-all").click();
            reason().value = "Draft text";
            fire(reason(), "input");
            el("cr-next").click();
            check(reason().value === "", "other question has no draft");
            check(citation().querySelector("span").textContent.includes(data.batches[0].questions[1].date),
              "listed effective date appears by the source link");
            el("cr-prev").click();
            check(reason().value === "Draft text", "question retains draft");
            const select = el("cr-batch");
            select.value = "pairs";
            fire(select, "change");
            check(!reason().value, "different batch with same question id is isolated");
            check(el("review-comment-source").href.endsWith("discussions/1023#discussioncomment-20350745"), "pair routing");
            check(!el("unsafe") && document.querySelectorAll(".cr-sides blockquote").length === 2, "plain-text paired provisions");
            check(document.querySelector(".cr-claim strong").textContent === "规范涉及主体" &&
              document.querySelector(".cr-claim span").textContent === "用人单位", "paired provisions show the regulated actor");
            check(Array.from(verdict().options, x => x.value).includes("conflict"), "pair assessments");
            const summary = document.querySelector(".cr-summary");
            check(summary.textContent.includes("有待核事项") && summary.textContent.includes("待核反例") &&
              !summary.textContent.includes("有分歧"), "agreement with a counterexample requires verification");
            el("cr-filter-split").click();
            check(!document.querySelectorAll(".cr-question").length, "shared counterexamples are not a judgment split");
            select.value = "demo-labor";
            fire(select, "change");
            check(reason().value === "Draft text", "batch retains draft");
            el("cr-language").click();
            check(confirmed === 1 && location.hash === fullHash, "language switch guards drafts");
            verdict().value = "yes";
            fire(verdict(), "change");
            el("review-comment-save").click();
            check(el("cr-progress-bar").value === 1, "save updates progress");
            el("cr-filter-unreviewed").click();
            check(document.querySelectorAll(".cr-question").length === 2, "unreviewed filter");
            reason().value = "Unsaved @draft";
            fire(reason(), "input");
            el("review-comment-copy").click();
            await tick();
            const markdown = el("review-comment-copy-fallback").value;
            check(markdown.includes("Unsaved") && !markdown.includes("@draft"), "safe markdown fallback");
            el("cr-export").click();
            const exported = JSON.parse(await download.text());
            check(exported.comments.length === 1 && exported.comments[0].reason === "Draft text", "only saved comment exported");
            check(exported.comments[0].batch.replay_sha256 === data.batches[0].sha256, "export version identity");
            el("cr-share").click();
            await tick();
            check(el("cr-share-fallback").value === "https://lean-cn-law.com/cross-review.html" + fullHash, "portable public link");
            el("cr-refresh").click();
            await tick();
            check(calls.length === 2 && calls[0][0] === "https://raw.githubusercontent.com/author/lean-cn-law/" +
              "a".repeat(40) + "/docs/review/cross-review/demo-labor/replay.json", "portable fetch path");
            check(calls[1][0].endsWith("/demo-labor/questions.jsonl"), "portable question path");
            check(calls[0][1].credentials === "omit" && calls[0][1].referrerPolicy === "no-referrer", "portable request privacy");
            check(reason().value === "Unsaved @draft" && !el("cr-notice").hidden, "offline refresh retains edit");
            location.hash = fullHash.slice(0, -64) + "0".repeat(64);
            await waitFor(() => el("comments").hidden, "unavailable version showing no comment form");
            check(location.hash.endsWith("0".repeat(64)), "does not silently replace unavailable version");
            el("cr-open-current").click();
            check(reason().value === "Unsaved @draft", "explicitly returning to original version keeps draft");
            location.hash = "#batch=obsolete";
            await waitFor(() => el("cr-notice").textContent.includes("已失效"), "stale route");
            const reference = data.batches[0].questions[2];
            location.hash = fullHash.replace(first.id, reference.id);
            await waitFor(() => !el("comments").hidden, "open reference question");
            check(document.querySelector(".cr-claim strong").textContent === "待核引用" &&
              document.querySelector(".cr-claim span").textContent === reference.headline, "reference question shows the cited rule");
        """
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory, "cross-review.html")
            page.write_text(self.build_page(payload, mock, probe), encoding="utf-8")
            self.visit(directory, page.as_uri())

    def test_renamed_portable_file_switches_language_in_place(self):
        payload = dict(portable=True, batches=[self.demo], stale=["obsolete"])
        mock = r"""
            const calls = [];
            window.fetch = url => { calls.push(url); throw new Error("Unexpected request"); };
        """
        probe = r"""
            const batch = JSON.parse(el("cross-data").textContent).batches[0];
            const fullHash = "#batch=" + batch.id + "&q=" + batch.questions[0].id + "&v=" + batch.sha256;
            const lang = new URLSearchParams(location.search).get("lang");
            const switcher = el("cr-language");
            const destination = new URL(switcher.href);
            check(location.hash === fullHash && destination.hash === fullHash, "preserve complete version fragment");
            check(destination.pathname === location.pathname && location.pathname.endsWith("/review-copy.html"),
              "language switch stays in the renamed file");
            check(!calls.length, "language switch stays offline");
            if (lang === "fr") {
              check(document.documentElement.lang === "zh-CN" && destination.search === "?lang=en",
                "ignore an unsupported language and use the generated language");
              switcher.click();
              return;
            }
            if (lang === "en") {
              check(document.documentElement.lang === "en" && document.title.startsWith("Cross-review workspace") &&
                el("cr-list-title").textContent === "Review queue" && destination.search === "?lang=zh",
                "the same file renders in English");
              location.hash = "#batch=obsolete";
              await waitFor(() => el("comments").hidden, "English stale route");
              check(el("cr-content").querySelector("a").href === "https://lean-cn-law.com/en/review.html",
                "English stale page points to the official review page");
              location.hash = fullHash;
              await waitFor(() => !el("comments").hidden, "restore pinned English route");
              switcher.click();
              return;
            }
            check(lang === "zh" && document.documentElement.lang === "zh-CN" &&
              document.title.startsWith("交叉复核工作台") && el("cr-list-title").textContent === "复核清单",
              "the same file switches back to Chinese");
            location.hash = "#batch=obsolete";
            await waitFor(() => el("comments").hidden, "Chinese stale route");
            check(el("cr-content").querySelector("a").href === "https://lean-cn-law.com/review.html",
              "Chinese stale page points to the official review page");
        """
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory, "review-copy.html")
            page.write_text(self.build_page(payload, mock, probe), encoding="utf-8")
            self.visit(directory, page.as_uri() + "?lang=fr")

    def test_live_refresh_and_digest_mismatch_in_english(self):
        payload = dict(portable=False, batches=[self.demo], stale=[])
        replay = base64.b64encode(self.replay_bytes).decode()
        questions = base64.b64encode(self.question_bytes).decode()
        mock = rf"""
            const calls = [];
            let mismatch = "";
            let offlineIndex = false;
            let downloads = 0;
            const anchorClick = HTMLAnchorElement.prototype.click;
            HTMLAnchorElement.prototype.click = function() {{
              if (this.download) downloads++;
              else anchorClick.call(this);
            }};
            window.fetch = async (url, opts) => {{
              calls.push([url, opts]);
              if (url === "../cross-review-index.json") {{
                if (offlineIndex) throw new Error("Offline index");
                return new Response(document.getElementById("cross-data").textContent);
              }}
              if (url.endsWith("/questions.jsonl")) {{
                if (mismatch === "questions") return new Response("{{}}");
                return new Response(Uint8Array.from(atob("{questions}"), c => c.charCodeAt(0)));
              }}
              if (mismatch === "replay") return new Response("{{}}");
              return new Response(Uint8Array.from(atob("{replay}"), c => c.charCodeAt(0)));
            }};
        """
        probe = r"""
            await waitFor(() => el("cr-source")?.textContent.includes("digests verified"), "verified live source");
            check(el("cr-list-title").textContent === "Review queue", "English labels");
            check(calls.length === 3 && calls[1][0].includes("/lean-cn-law/lean-cn-law/main/"), "main replay path");
            check(calls[2][0].endsWith("/demo-labor/questions.jsonl"), "main question path");
            check(calls.every(([, options]) => options.cache === "no-store"), "no cache");
            el("review-comment-reason").value = "Local draft";
            fire(el("review-comment-reason"), "input");
            mismatch = "questions";
            el("cr-refresh").click();
            await waitFor(() => el("cr-notice").textContent.includes("question digest differs"), "question digest mismatch");
            el("cr-export").click();
            check(el("cr-notice").textContent.includes("question digest differs") &&
              el("cr-notice").textContent.includes("no saved comments"), "empty export keeps the question digest warning");
            mismatch = "replay";
            el("cr-refresh").click();
            await waitFor(() => el("cr-notice").textContent.includes("replay digest differs"), "digest mismatch message");
            check(el("cr-source").textContent.includes("Bundled snapshot"), "fallback status");
            check(el("review-comment-reason").value === "Local draft", "live mismatch keeps draft");
            el("review-comment-verdict").value = "yes";
            fire(el("review-comment-verdict"), "change");
            el("review-comment-save").click();
            el("cr-export").click();
            check(downloads === 1 && el("cr-notice").textContent.includes("replay digest differs") &&
              el("cr-notice").textContent.includes("download has started"), "download keeps the replay digest warning");
            offlineIndex = true;
            el("cr-refresh").click();
            await waitFor(() => el("cr-notice").textContent.includes("could not be refreshed"), "index failure message");
            check(document.querySelector(".cr-mobile-nav").offsetWidth > 0, "mobile jump links");
            el("cr-toggle-comparison").click();
            const row = el("cr-compare-fields").firstElementChild;
            const cells = row.querySelectorAll('[role="cell"]');
            check(cells[1].getBoundingClientRect().top > cells[0].getBoundingClientRect().top &&
              cells[1].querySelector(".cr-compare-mobile-name").offsetWidth > 0, "mobile stacks named opinions per field");
            check(document.documentElement.scrollWidth <= innerWidth, "mobile comparison fits the viewport");
            const deepLink = location.hash;
            document.querySelector('[data-jump="comments"]').click();
            check(document.activeElement === el("comments") && location.hash === deepLink, "mobile jump preserves route");
        """
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory, "en/cross-review.html")
            page.parent.mkdir()
            page.write_text(self.build_page(payload, mock, probe, "en"), encoding="utf-8")
            handler = partial(Handler, directory=directory)
            with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
                thread = Thread(target=server.serve_forever, daemon=True)
                thread.start()
                try:
                    self.visit(directory, f"http://127.0.0.1:{server.server_port}/en/cross-review.html", "480,915")
                finally:
                    server.shutdown()
                    thread.join()


if __name__ == "__main__":
    unittest.main()
