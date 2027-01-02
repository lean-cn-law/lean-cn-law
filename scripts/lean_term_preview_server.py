"""Opt-in, read-only Lean language server preview for indexed term references."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import threading
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import urlsplit
from urllib.request import url2pathname

from check_term_import_cycles import HeaderCache, PreviewBuffer, preview_buffers
from lean_term_preview_protocol import (
    CheckedVersion, CodeActionRequest, InfoViewRequest, NavigationRequest, SemanticTokensRequest,
    apply_editor_changes,
)


def read_message(stream):
    size = None
    while (row := stream.readline()) not in (b"\r\n", b"\n"):
        if not row:
            return None
        name, value = row.split(b":", 1)
        if name.lower() == b"content-length":
            size = int(value)
    if size is None or not 0 <= size <= 64 * 1024 * 1024:
        raise ValueError("Invalid Lean protocol Content-Length")
    payload = stream.read(size)
    if len(payload) != size:
        raise EOFError("Truncated Lean protocol message")
    return json.loads(payload)


def write_message(stream, message):
    payload = json.dumps(message, ensure_ascii=False, separators=(",", ":")).encode()
    stream.write(f"Content-Length: {len(payload)}\r\n\r\n".encode() + payload)
    stream.flush()


@dataclass
class Document:
    relative: str
    text: str
    version: int


def notification(method, params):
    return {"jsonrpc": "2.0", "method": method, "params": params}


class PreviewServer:
    def __init__(self, root, plan, to_lean, to_editor):
        self.root = root.resolve()
        self.plan, self.to_lean, self.to_editor = plan, to_lean, to_editor
        self.documents: dict[str, Document] = {}
        self.checked: dict[str, CheckedVersion] = {}
        self.pending = {}
        self.sequence = 0
        self.last_problem = None

    def path_for(self, uri):
        parts = urlsplit(uri)
        if parts.scheme != "file" or parts.netloc:
            return None
        path = Path(url2pathname(parts.path)).resolve()
        if path.suffix != ".lean" or not path.is_relative_to(self.root / "CnLaw"):
            return None
        return path.relative_to(self.root).as_posix()

    def replan(self, *, opened=None, changed=None):
        sources = {doc.relative: doc.text for doc in self.documents.values()}
        try:
            plans = self.plan(sources) if sources else {}
            self.last_problem = None
        except (ValueError, OSError, subprocess.SubprocessError) as exc:
            # Drop prior injected text too: a failed dependency check must not
            # continue to typecheck some documents with now-invalid imports.
            plans = {relative: PreviewBuffer(text, 0, 0) for relative, text in sources.items()}
            problem = str(exc)
            if self.last_problem != problem:
                self.last_problem = problem
                self.to_editor(notification("window/logMessage", {
                    "type": 1, "message": f"术语预览未导入：{problem}",
                }))
        for uri, doc in self.documents.items():
            overlay = plans[doc.relative]
            previous = self.checked.get(uri)
            if uri != changed and previous and previous.overlay == overlay:
                continue
            self.sequence += 1
            self.checked[uri] = CheckedVersion(doc.version, self.sequence, overlay)
            if uri == opened:
                self.to_lean(notification("textDocument/didOpen", {"textDocument": {
                    "uri": uri, "languageId": "lean4", "version": self.sequence,
                    "text": overlay.text,
                }}))
            else:
                self.to_lean(notification("textDocument/didChange", {
                    "textDocument": {"uri": uri, "version": self.sequence},
                    "contentChanges": [{"text": overlay.text}],
                }))

    def from_editor(self, message):
        method = message.get("method")
        params = message.get("params") or {}
        identifier = message.get("id")
        document = params.get("textDocument", {})
        uri = document.get("uri", params.get("uri"))
        if method == "textDocument/didOpen" and (relative := self.path_for(uri)):
            self.documents[uri] = Document(relative, document["text"], document["version"])
            self.replan(opened=uri, changed=uri)
            return
        if uri in self.documents:
            doc = self.documents[uri]
            if method == "textDocument/didChange":
                doc.text = apply_editor_changes(doc.text, params["contentChanges"])
                doc.version = document["version"]
                self.replan(changed=uri)
                return
            if method == "textDocument/didClose":
                del self.documents[uri]
                del self.checked[uri]
                self.to_lean(message)
                self.replan()
                return
            state = self.checked[uri]
            if method == "textDocument/waitForDiagnostics":
                message = {**message, "params": {**params, "version": state.lean_version}}
            elif identifier is not None:
                if method.startswith("textDocument/semanticTokens/") and state.overlay.generated_lines \
                        and method.rsplit("/", 1)[-1] in {"full", "range", "delta"}:
                    request, original_method, mapped = SemanticTokensRequest.prepare(method, params, state)
                    message = {**message, "method": original_method}
                elif method == "textDocument/codeAction" and (
                        state.overlay.generated_lines or state.editor_version != state.lean_version):
                    request, mapped = CodeActionRequest.prepare(params, state)
                elif method == "$/lean/rpc/call" and state.overlay.generated_lines:
                    request, mapped = InfoViewRequest.prepare(params, state)
                elif method in ("$/lean/plainGoal", "$/lean/plainTermGoal"):
                    request = InfoViewRequest(method, uri, state)
                    mapped = {**params, "position": state.lean_position(params["position"])}
                else:
                    request, mapped = NavigationRequest.prepare(method, params, self.checked)
                if request is not None:
                    self.pending[identifier] = (request, self.checked.copy())
                    message = {**message, "params": mapped}
                elif state.overlay.generated_lines and (method.startswith("textDocument/")
                                                        or method == "$/lean/rpc/call"):
                    # Never forward a position-sensitive request with known-wrong
                    # coordinates or let unsupported code actions edit the source.
                    self.to_editor({"jsonrpc": "2.0", "id": identifier, "result": None})
                    return
        self.to_lean(message)

    def from_lean(self, message):
        method = message.get("method")
        params = message.get("params") or {}
        uri = params.get("uri", (params.get("textDocument") or {}).get("uri"))
        if method == "textDocument/publishDiagnostics" and uri in self.checked:
            mapped = self.checked[uri].remap_diagnostics(params)
            if mapped is None:
                return
            message = {**message, "params": mapped}
        elif method == "$/lean/fileProgress" and uri in self.checked:
            state = self.checked[uri]
            document = params["textDocument"]
            if document.get("version") != state.lean_version:
                return
            processing = []
            for item in params["processing"]:
                start, end = item["range"]["start"], item["range"]["end"]
                anchor = {"line": state.overlay.insertion_line, "character": 0}
                first = state.overlay.source_line(start["line"])
                last = state.overlay.source_line(end["line"])
                span = {"start": {**start, "line": first} if first is not None else anchor,
                        "end": {**end, "line": last} if last is not None else anchor}
                processing.append({**item, "range": span})
            message = {**message, "params": {**params, "processing": processing,
                       "textDocument": {**document, "version": state.editor_version}}}
        elif method is None and (pending := self.pending.pop(message.get("id"), None)):
            if "result" in message:
                request, submitted = pending
                message = {**message, "result": request.restore(message["result"], submitted,
                                                                self.checked)}
        self.to_editor(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path)
    parser.add_argument("--revision")
    parser.add_argument("--embedded-tests", action="store_true")
    parser.add_argument("lean_command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if bool(args.index) != bool(args.revision) or not (args.index or args.embedded_tests):
        parser.error("specify --embedded-tests or both --index and --revision")
    if args.index and args.index.suffix != ".sqlite":
        parser.error("live preview requires the indexed .sqlite catalogue; create it with term_binding_index.py")
    command = args.lean_command
    if command and command[0] == "--":
        command = command[1:]
    if not command:
        parser.error("pass the actual Lean server command after --")
    root = Path.cwd()
    process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    lock = threading.RLock()
    header_cache = HeaderCache(prefer_native=True)
    def plan(buffers):
        if args.index:
            output = preview_buffers(root, buffers, args.index, args.revision, header_cache=header_cache)
        else:
            output = {name: PreviewBuffer(text, 0, 0) for name, text in buffers.items()}
        if args.embedded_tests:
            from embedded_test_preview import with_tests
            for name, overlay in output.items():
                try:
                    output[name] = with_tests(root, name, overlay)
                except (ValueError, OSError) as error:
                    write_message(sys.stdout.buffer, notification("window/logMessage", {
                        "type": 1, "message": f"{name}: embedded tests disabled: {error}",
                    }))
        return output

    server = PreviewServer(root, plan,
        lambda msg: write_message(process.stdin, msg),
        lambda msg: write_message(sys.stdout.buffer, msg))

    def relay_lean():
        while (message := read_message(process.stdout)) is not None:
            with lock:
                server.from_lean(message)

    reader = threading.Thread(target=relay_lean, daemon=True)
    reader.start()
    try:
        while (message := read_message(sys.stdin.buffer)) is not None:
            with lock:
                server.from_editor(message)
            if message.get("method") == "exit":
                break
    finally:
        process.stdin.close()
        try:
            process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            process.terminate()
            process.wait(timeout=3)
        reader.join(timeout=1)


if __name__ == "__main__":
    main()
