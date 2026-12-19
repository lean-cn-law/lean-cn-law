"""Optional real-article test: run through Lake's source and object paths."""

import json
import os
from pathlib import Path
import queue
import subprocess
import sys
import threading
import time
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
ROOT = SCRIPTS.parent
sys.path.insert(0, str(SCRIPTS))
from lean_term_preview_server import read_message, write_message


class RpcError(RuntimeError):
    def __init__(self, method, error):
        super().__init__(f"{method}: {error}")
        self.code = error["code"]


class LeanSession:
    def __init__(self, command, uri, text):
        self.count = 0
        self.events = queue.Queue()
        self.process = subprocess.Popen(command, cwd=ROOT, stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE)
        self.reader = threading.Thread(target=self.read, daemon=True)
        self.reader.start()
        self.uri = uri
        self.request("initialize", {"rootUri": ROOT.as_uri(), "capabilities": {
            "textDocument": {"definition": {"linkSupport": True}},
        }})
        self.send("initialized", {})
        self.send("textDocument/didOpen", {"textDocument": {
            "uri": uri, "languageId": "lean4", "version": 1, "text": text,
        }})

    def read(self):
        try:
            while (message := read_message(self.process.stdout)) is not None:
                self.events.put(message)
        finally:
            self.events.put(None)

    def send(self, method, params, id=None):
        message = {"jsonrpc": "2.0", "method": method, "params": params}
        if id is not None:
            message["id"] = id
        write_message(self.process.stdin, message)

    def request(self, method, params):
        self.count += 1
        self.send(method, params, self.count)
        deadline = time.monotonic() + 90
        while (remaining := deadline - time.monotonic()) > 0:
            message = self.events.get(timeout=remaining)
            if message is None:
                raise RuntimeError("Lean stopped unexpectedly")
            if "method" in message and "id" in message:
                write_message(self.process.stdin, {"jsonrpc": "2.0", "id": message["id"],
                                                   "result": None})
                continue
            if message.get("id") == self.count:
                if "error" in message:
                    raise RpcError(method, message["error"])
                return message["result"]
        raise TimeoutError(f"No Lean response to {method}")

    def close(self):
        if self.process.poll() is None:
            # The Lean watchdog treats EOF without shutdown as abnormal.
            self.request("shutdown", {})
            self.send("exit", {})
        self.process.stdin.close()
        try:
            self.process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            self.process.terminate()
            self.process.wait(timeout=3)
        finally:
            self.reader.join(timeout=1)
            self.process.stdout.close()


@unittest.skipUnless(os.environ.get("CNLAW_REAL_PREVIEW_INDEX")
                     and os.environ.get("CNLAW_REAL_PREVIEW_REVISION"),
                     "Requires a built checkout and a pinned terminology index")
class RealArticlePreviewTest(unittest.TestCase):
    @unittest.skipUnless(os.name == "posix", "POSIX VS Code launch path")
    def test_embedded_article_goals_and_diagnostics_track_unsaved_text(self):
        chapter = ROOT / "CnLaw/Semantics/Constitution/1-GeneralPrinciples"
        file = chapter / "001-StateNature.lean"
        original = file.read_bytes()
        self.addCleanup(lambda: self.assertEqual(file.read_bytes(), original))
        source = original.decode("utf-8")
        end = "CNLAW-END-TESTS -/"
        extra = "example : True := by\n  trivial\n#guard (2 + 2 : Nat) == 5\n"
        edited = source.replace(end, extra + end)
        line = source.splitlines().index(end)
        uri = file.resolve().as_uri()
        server = LeanSession([str(SCRIPTS / "embedded-preview-bin/lake"), "serve", "--", str(ROOT)],
                             uri, edited)
        self.addCleanup(server.close)

        def inspect(version):
            server.request("textDocument/waitForDiagnostics", {"uri": uri, "version": version})
            session = server.request("$/lean/rpc/connect", {"uri": uri})["sessionId"]
            point = {"textDocument": {"uri": uri}, "position": {"line": line + 1, "character": 2}}
            def call(method, params):
                return server.request("$/lean/rpc/call", {
                    **point, "sessionId": session, "method": "Lean.Widget." + method, "params": params,
                })
            errors = [d for d in call("getInteractiveDiagnostics", {}) if d.get("severity") == 1]
            self.assertEqual([d["range"]["start"]["line"] for d in errors],
                             [line + 2] if version == 1 else [], errors[:2])
            goals = call("getInteractiveGoals", point)
            self.assertTrue(goals["goals"])

        inspect(1)
        server.send("textDocument/didChange", {"textDocument": {"uri": uri, "version": 2},
                    "contentChanges": [{"text": edited.replace(extra, extra.replace("== 5", "== 4"))}]})
        inspect(2)

    def test_article1_scoping_retains_candidates_and_required_context(self):
        from query_terminology import lookup_database

        index = Path(os.environ["CNLAW_REAL_PREVIEW_INDEX"])
        revision = os.environ["CNLAW_REAL_PREVIEW_REVISION"]
        prefix = "CnLaw.Semantics.Constitution.StateInstitutions."
        terms = {"stateNature.workerClassTerm": 4, "stateNature.workerPeasantAllianceTerm": 1,
                 "stateNature.socialismTerm": 3, "prohibitUndermine.organizationTerm": 2,
                 "prohibitUndermine.personTerm": 2}
        for term, minimum in terms.items():
            for edition in ("1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15",
                            "2004-03-14", "2018-03-11"):
                for selector in ("edition", "effective_on"):
                    with self.subTest(term=term, edition=edition, selector=selector):
                        def candidates(**scope):
                            result = lookup_database(index, revision, prefix + term,
                                                     **{selector: edition}, **scope)
                            self.assertEqual(len(result["matches"]), 1)
                            row = result["matches"][0]
                            self.assertEqual(row["selectedDefinition"]["edition"], edition)
                            return row["models"]

                        all_models = candidates()
                        scoped = candidates(law="cn_01_001", article="1")
                        self.assertGreaterEqual(len(all_models), minimum)
                        self.assertCountEqual(scoped, all_models)
                        if term == "stateNature.socialismTerm" and selector == "effective_on":
                            narrow = [m for m in scoped if m["model"] == "article1SocialismAtDate"]
                            self.assertEqual(len(narrow), 1)
                            self.assertEqual(narrow[0]["requiredContextSource"], {
                                "location": "cn_01_001:2018-03-11:1:2",
                                "quotation": "中国共产党领导是中国特色社会主义最本质的特征。"})
                            self.assertEqual(narrow[0]["recordedSourceStatus"],
                                             "recorded-in-force" if edition == "2018-03-11"
                                             else "outside-required-context")

    def test_article2_macro_reference_jumps_to_numbered_article1_without_explicit_import(self):
        chapter = ROOT / "CnLaw/Semantics/Constitution/1-GeneralPrinciples"
        file = chapter / "002-PopularSovereignty.lean"
        provider = chapter / "001-StateNature.lean"
        old = file.read_bytes()
        self.addCleanup(lambda: self.assertEqual(file.read_bytes(), old))
        explicit_import = "import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»"
        original = old.decode("utf-8")
        authored = "".join(line for line in original.splitlines(keepends=True)
                           if line.rstrip("\r\n") != explicit_import)
        self.assertNotEqual(authored, original)
        uri = file.resolve().as_uri()
        server = LeanSession([sys.executable, str(SCRIPTS / "lean_term_preview_server.py"),
            "--index", os.environ["CNLAW_REAL_PREVIEW_INDEX"],
            "--revision", os.environ["CNLAW_REAL_PREVIEW_REVISION"], "--", "lean", "--server"],
            uri, authored)
        self.addCleanup(server.close)
        server.request("textDocument/waitForDiagnostics", {"uri": uri, "version": 1})
        session = server.request("$/lean/rpc/connect", {"uri": uri})["sessionId"]
        for name in ("stateNature.prcTerm", "stateNature.subject"):
            with self.subTest(name=name):
                lines = authored.splitlines()
                ix = next(i for i, text in enumerate(lines) if name in text)
                point = {"textDocument": {"uri": uri}, "position": {
                    "line": ix, "character": lines[ix].index(name) + len("stateNature."),
                }}
                links = server.request("textDocument/definition", point)
                self.assertTrue(links, name)
                self.assertEqual(links[0]["targetUri"], provider.resolve().as_uri())
                self.assertEqual(links[0]["originSelectionRange"]["start"]["line"], ix)
                target = links[0]["targetSelectionRange"]
                self.assertTrue(target["start"]["character"] < target["end"]["character"])
        diagnostics = server.request("$/lean/rpc/call", {
            **point, "sessionId": session, "method": "Lean.Widget.getInteractiveDiagnostics",
            "params": {},
        })
        self.assertEqual([d for d in diagnostics if d.get("severity") == 1], [])

    def test_rapid_remove_and_restore_term_import_keeps_current_infoview_position(self):
        file = ROOT / "CnLaw/Semantics/Constitution/1-GeneralPrinciples/002-PopularSovereignty.lean"
        old = file.read_bytes()
        self.addCleanup(lambda: self.assertEqual(file.read_bytes(), old))
        source = old.decode("utf-8").replace(
            "import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»\n", "")
        tail = 'def previewIntentionalError : Nat := /-𠀀é-/ "not a natural number"'
        # Shift both the goal and the deliberate error after the initial check.
        initial = source + "\n" + tail + "\n"
        good = initial.replace("formalized_article article2", "\nformalized_article article2")
        self.assertNotEqual(initial, good)
        without = good.replace("use_term stateNature.prcTerm =>", "")
        self.assertNotEqual(good, without)
        uri = file.resolve().as_uri()
        server = LeanSession([sys.executable, str(SCRIPTS / "lean_term_preview_server.py"),
            "--index", os.environ["CNLAW_REAL_PREVIEW_INDEX"],
            "--revision", os.environ["CNLAW_REAL_PREVIEW_REVISION"], "--", "lean", "--server"],
            uri, initial)
        self.addCleanup(server.close)
        server.request("textDocument/waitForDiagnostics", {"uri": uri, "version": 1})
        old_session = server.request("$/lean/rpc/connect", {"uri": uri})["sessionId"]
        for version, text in ((2, without), (3, good), (4, without), (5, good)):
            server.send("textDocument/didChange", {"textDocument": {
                "uri": uri, "version": version,
            }, "contentChanges": [{"text": text}]})
        server.request("textDocument/waitForDiagnostics", {"uri": uri, "version": 5})
        new_session = server.request("$/lean/rpc/connect", {"uri": uri})["sessionId"]
        lines = good.splitlines()
        ix = next(i for i, text in enumerate(lines) if "stateNature.subject =>" in text)
        point = {"textDocument": {"uri": uri}, "position": {
            "line": ix, "character": lines[ix].index("stateNature.subject") + len("stateNature."),
        }}
        goal_parameters = {**point, "method": "Lean.Widget.getInteractiveTermGoal", "params": point}
        # Lean 4.36 allocates a fresh ID on each connect. The previous session
        # can survive an edit, but it must never expose the old document.
        try:
            old_result = server.request("$/lean/rpc/call", {**goal_parameters, "sessionId": old_session})
        except RpcError as error:
            self.assertEqual(error.code, -32900)  # rpcNeedsReconnect
        else:
            self.assertEqual(old_result["range"]["start"]["line"], ix)
        unused = next(str(i) for i in range(3) if str(i) not in (old_session, new_session))
        with self.assertRaises(RpcError) as rejected:
            server.request("$/lean/rpc/call", {**goal_parameters, "sessionId": unused})
        self.assertEqual(rejected.exception.code, -32900)
        result = server.request("$/lean/rpc/call", {**goal_parameters, "sessionId": new_session})
        self.assertEqual(result["range"]["start"]["line"], ix)
        diagnostics = server.request("$/lean/rpc/call", {
            **point, "sessionId": new_session, "method": "Lean.Widget.getInteractiveDiagnostics",
            "params": {},
        })
        errs = [d for d in diagnostics if d.get("severity") == 1]
        self.assertEqual(len(errs), 1, errs)
        pos = errs[0]["range"]["start"]
        self.assertEqual(pos["line"], len(lines) - 1)
        self.assertEqual(pos["character"], len(tail.split('"')[0].encode("utf-16-le")) // 2)
