"""Optional real-article test: run through Lake's source and object paths."""

import json
import os
from pathlib import Path, PurePosixPath
import queue
import re
import subprocess
import sys
import threading
import time
import unittest
from urllib.parse import urlsplit
from urllib.request import url2pathname

SCRIPTS = Path(__file__).resolve().parents[2]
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


def registered_editor_cases():
    cases = sorted((ROOT / "CnLaw/Semantics").glob("*/Tests/Editor/term-preview.json"))
    if not cases:
        raise ValueError("no registered project editor fixtures")
    return [(p.parent.parent.parent.name, json.loads(p.read_text(encoding="utf8"))) for p in cases]


class RegisteredEditorCases(unittest.TestCase):
    def test_registered_inputs_still_name_provider_and_consumer_nodes(self):
        for label, case in registered_editor_cases():
            with self.subTest(case=label):
                provider = (ROOT / case["provider"]).read_text(encoding="utf8")
                consumer = (ROOT / case["consumer"]).read_text(encoding="utf8")
                term, binding = case["references"]
                self.assertIn(f'export_term {term.rsplit(".", 1)[1]}', provider)
                self.assertIn(f"use_term {term}", consumer)
                self.assertIn(binding, consumer)
                self.assertIn(f"formalized_article {case['consumerArticle']}", consumer)


@unittest.skipUnless(os.environ.get("CNLAW_REAL_PREVIEW_INDEX")
                     and os.environ.get("CNLAW_REAL_PREVIEW_REVISION"),
                     "Requires a built checkout and a pinned terminology index")
class RealArticlePreviewTest(unittest.TestCase):
    @staticmethod
    def provider_import(case):
        from lean_module_path import module_name_for_path

        return "import " + module_name_for_path(PurePosixPath(case["provider"]))

    @unittest.skipUnless(os.name == "posix", "POSIX VS Code launch path")
    def test_embedded_article_goals_and_diagnostics_track_unsaved_text(self):
        for label, case in registered_editor_cases():
            with self.subTest(case=label):
                self.check_embedded_goals(case)

    def check_embedded_goals(self, case):
        file = ROOT / case["provider"]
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

    def test_scoping_retains_candidates_and_required_context(self):
        for label, case in registered_editor_cases():
            with self.subTest(case=label):
                self.check_scoping(case["lookup"])

    def check_scoping(self, case):
        from query_terminology import lookup_database

        index = Path(os.environ["CNLAW_REAL_PREVIEW_INDEX"])
        revision = os.environ["CNLAW_REAL_PREVIEW_REVISION"]
        required = case["requiredContext"]
        for term, minimum in case["terms"].items():
            for edition in case["editions"]:
                for selector in ("edition", "effective_on"):
                    with self.subTest(term=term, edition=edition, selector=selector):
                        def candidates(**scope):
                            result = lookup_database(index, revision, case["namespace"] + "." + term,
                                                     **{selector: edition}, **scope)
                            self.assertEqual(len(result["matches"]), 1)
                            row = result["matches"][0]
                            self.assertEqual(row["selectedDefinition"]["edition"], edition)
                            return row["models"]

                        all_models = candidates()
                        scoped = candidates(law=case["law"], article=case["article"])
                        self.assertGreaterEqual(len(all_models), minimum)
                        self.assertCountEqual(scoped, all_models)
                        if term == required["term"] and selector == "effective_on":
                            narrow = [m for m in scoped if m["model"] == required["model"]]
                            self.assertEqual(len(narrow), 1)
                            self.assertEqual(narrow[0]["requiredContextSource"], {
                                "location": required["location"], "quotation": required["quotation"]})
                            self.assertEqual(narrow[0]["recordedSourceStatus"],
                                             "recorded-in-force" if edition == required["edition"]
                                             else "outside-required-context")

    def test_macro_reference_jumps_to_numbered_provider_without_explicit_import(self):
        for label, case in registered_editor_cases():
            with self.subTest(case=label):
                self.check_reference(case)

    def check_reference(self, case):
        file = ROOT / case["consumer"]
        provider = ROOT / case["provider"]
        old = file.read_bytes()
        self.addCleanup(lambda: self.assertEqual(file.read_bytes(), old))
        explicit_import = self.provider_import(case)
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
        for name in case["references"]:
            with self.subTest(name=name):
                lines = authored.splitlines()
                ix = next(i for i, text in enumerate(lines) if name in text)
                point = {"textDocument": {"uri": uri}, "position": {
                    "line": ix, "character": lines[ix].index(name) + name.rfind(".") + 1,
                }}
                links = server.request("textDocument/definition", point)
                self.assertTrue(links, name)
                target_uri = urlsplit(links[0]["targetUri"])
                self.assertEqual((target_uri.scheme, target_uri.netloc), ("file", ""))
                target_path = target_uri.path
                if os.name == "nt":
                    # Lean can escape the colon of a Windows drive in file URIs.
                    target_path = re.sub(r"^/([A-Za-z])%3[Aa](?=/)", r"/\1:", target_path)
                self.assertEqual(Path(url2pathname(target_path)).resolve(), provider.resolve())
                self.assertEqual(links[0]["originSelectionRange"]["start"]["line"], ix)
                target = links[0]["targetSelectionRange"]
                self.assertTrue(target["start"]["character"] < target["end"]["character"])
        diagnostics = server.request("$/lean/rpc/call", {
            **point, "sessionId": session, "method": "Lean.Widget.getInteractiveDiagnostics",
            "params": {},
        })
        self.assertEqual([d for d in diagnostics if d.get("severity") == 1], [])

    def test_rapid_remove_and_restore_term_import_keeps_current_infoview_position(self):
        for label, case in registered_editor_cases():
            with self.subTest(case=label):
                self.check_rapid_edits(case)

    def check_rapid_edits(self, case):
        file = ROOT / case["consumer"]
        term, reference = case["references"]
        old = file.read_bytes()
        self.addCleanup(lambda: self.assertEqual(file.read_bytes(), old))
        source = old.decode("utf-8").replace(
            self.provider_import(case) + "\n", "")
        tail = 'def previewIntentionalError : Nat := /-𠀀é-/ "not a natural number"'
        # Shift both the goal and the deliberate error after the initial check.
        initial = source + "\n" + tail + "\n"
        marker = "formalized_article " + case["consumerArticle"]
        good = initial.replace(marker, "\n" + marker)
        self.assertNotEqual(initial, good)
        # Remove the complete use site, including a local name or root role.
        # Keep its newline so only the deliberate marker edit shifts the goal.
        without = re.sub(rf"(?m)^[ \t]*use_term[ \t]+{re.escape(term)}[ \t]+[^\n]*?=>[ \t]*$", "", good)
        self.assertNotIn(f"use_term {term} ", without)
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
        ix = next(i for i, text in enumerate(lines) if f"{reference} =>" in text)
        point = {"textDocument": {"uri": uri}, "position": {
            "line": ix, "character": lines[ix].index(reference) + reference.rfind(".") + 1,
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
