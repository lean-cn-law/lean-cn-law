"""Map Lean diagnostics back to immutable editor buffer revisions."""
from __future__ import annotations

from dataclasses import dataclass

from check_term_import_cycles import PreviewBuffer


def offset_at_utf16(text: str, line: int, character: int) -> int:
    """Translate the editor protocol's UTF-16 position without splitting a character."""
    rows = text.split("\n")
    if not 0 <= line < len(rows) or character < 0:
        raise ValueError("Invalid editor position")
    offset = sum(len(s) + 1 for s in rows[:line])
    visible = rows[line].removesuffix("\r")
    units = 0
    for i, ch in enumerate(visible):
        if units == character:
            return offset + i
        units += 2 if ord(ch) > 0xFFFF else 1
        if units > character:
            raise ValueError("Editor position splits a UTF-16 surrogate pair")
    if units != character:
        raise ValueError("Editor column is beyond the source line")
    return offset + len(visible)


def apply_editor_changes(text: str, changes: list[dict]) -> str:
    """Apply incremental changes in the order sent by the editor."""
    for change in changes:
        if "range" not in change:
            text = change["text"]
            continue
        left, right = change["range"]["start"], change["range"]["end"]
        start = offset_at_utf16(text, left["line"], left["character"])
        stop = offset_at_utf16(text, right["line"], right["character"])
        if stop < start:
            raise ValueError("Reversed editor range")
        text = text[:start] + change["text"] + text[stop:]
    return text


@dataclass(frozen=True)
class CheckedVersion:
    editor_version: int
    lean_version: int
    overlay: PreviewBuffer

    def lean_position(self, position: dict) -> dict:
        return {**position, "line": self.overlay.lean_line(position["line"])}

    def editor_range(self, span: dict) -> dict | None:
        start, end = span["start"], span["end"]
        first = self.overlay.source_line(start["line"])
        last = self.overlay.source_line(end["line"])
        if first is None or last is None:
            return None
        return {"start": {**start, "line": first}, "end": {**end, "line": last}}

    def remap_diagnostics(self, params: dict) -> dict | None:
        """Ignore obsolete versions, but never hide failures in generated imports."""
        if params.get("version") != self.lean_version:
            return None
        return {**params, "version": self.editor_version,
                "diagnostics": self.editor_diagnostics(params["diagnostics"], params.get("uri"))}

    def editor_diagnostics(self, diagnostics: list[dict], uri: str | None) -> list[dict]:
        """Keep InfoView's structured message and opaque RPC references intact."""
        at = {"line": self.overlay.insertion_line, "character": 0}
        anchor = {"start": at, "end": at}
        mapped = []
        for diagnostic in diagnostics:
            item = dict(diagnostic)
            span = self.editor_range(item["range"])
            if span is None:
                overlay = self.overlay
                if overlay.helper_lines and item["range"]["start"]["line"] >= overlay.helper_line:
                    marker = {"line": overlay.helper_line - overlay.inserted_lines, "character": 0}
                    span, label = {"start": marker, "end": marker}, "[回归辅助模块] "
                else:
                    span, label = anchor, "[术语导入] "
                if isinstance(item["message"], str):
                    item["message"] = label + item["message"]
            item["range"] = span
            if "fullRange" in item:
                item["fullRange"] = self.editor_range(item["fullRange"]) or item["range"]
            if "relatedInformation" in item and uri is not None:
                item["relatedInformation"] = [
                    {**info, "location": {**loc, "range": self.editor_range(loc["range"]) or anchor}}
                    if (loc := info["location"])["uri"] == uri else info
                    for info in item["relatedInformation"]
                ]
            mapped.append(item)
        return mapped


_POSITION_REQUESTS = frozenset({
    "textDocument/hover", "textDocument/definition", "textDocument/declaration",
    "textDocument/typeDefinition", "textDocument/implementation", "textDocument/references",
})


@dataclass(frozen=True)
class NavigationRequest:
    """Translate these request schemas only; other methods need their own mapping."""

    method: str
    uri: str
    source: CheckedVersion

    @classmethod
    def prepare(cls, method: str, params: dict, checked: dict[str, CheckedVersion]
                ) -> tuple[NavigationRequest | None, dict]:
        if method not in _POSITION_REQUESTS:
            return None, params
        uri = params["textDocument"]["uri"]
        source = checked.get(uri)
        if source is None:
            return None, params
        return cls(method, uri, source), {
            **params, "position": source.lean_position(params["position"]),
        }

    def restore(self, result: dict | list | None, submitted: dict[str, CheckedVersion],
                current: dict[str, CheckedVersion]) -> dict | list | None:
        """Never use the coordinates of a newer buffer for an older answer."""
        if current.get(self.uri) != self.source or result is None:
            return None
        if self.method == "textDocument/hover":
            if "range" not in result:
                return result
            span = self.source.editor_range(result["range"])
            return {**result, "range": span} if span is not None else None

        def location(item: dict) -> dict | None:
            uri = item.get("targetUri", item.get("uri"))
            state = submitted.get(uri)
            if current.get(uri) != state:
                return None
            item = dict(item)
            if state is not None:
                for key in ("range", "targetRange", "targetSelectionRange"):
                    if key in item:
                        span = state.editor_range(item[key])
                        if span is None:
                            return None
                        item[key] = span
            if "originSelectionRange" in item:
                origin = self.source.editor_range(item["originSelectionRange"])
                if origin is None:
                    return None
                item["originSelectionRange"] = origin
            return item

        if isinstance(result, list):
            return [value for item in result if (value := location(item)) is not None]
        return location(result)


@dataclass(frozen=True)
class InfoViewRequest:
    """Map selected built-in InfoView RPCs by their exact Lean schemas."""

    method: str
    uri: str
    source: CheckedVersion

    @classmethod
    def prepare(cls, params: dict, state: CheckedVersion
                ) -> tuple[InfoViewRequest | None, dict]:
        method = params["method"]
        uri = params["textDocument"]["uri"]
        inner = params["params"]
        if method in {"Lean.Widget.getInteractiveGoals", "Lean.Widget.getInteractiveTermGoal"}:
            if inner["textDocument"]["uri"] != uri:
                return None, params
            inner = {**inner, "position": state.lean_position(inner["position"])}
        elif method == "Lean.Widget.getInteractiveDiagnostics":
            if (span := inner.get("lineRange")) is not None:
                inner = {**inner, "lineRange": {
                    "start": state.overlay.lean_line(span["start"]),
                    "end": state.overlay.lean_line(span["end"]),
                }}
        elif method not in {
            "Lean.Widget.getGoToLocation",
            "Lean.Widget.InteractiveDiagnostics.infoToInteractive",
            "Lean.Widget.InteractiveDiagnostics.msgToInteractive",
            "Lean.Widget.lazyTraceChildrenToInteractive",
        }:
            return None, params
        return cls(method, uri, state), {
            **params, "position": state.lean_position(params["position"]), "params": inner,
        }

    def restore(self, result: dict | list | None, submitted: dict[str, CheckedVersion],
                current: dict[str, CheckedVersion]) -> dict | list | None:
        if current.get(self.uri) != self.source or result is None:
            return None
        if self.method == "Lean.Widget.getInteractiveDiagnostics":
            return self.source.editor_diagnostics(result, self.uri)
        if self.method == "Lean.Widget.getGoToLocation":
            return NavigationRequest("textDocument/definition", self.uri, self.source).restore(
                result, submitted, current)
        if self.method in {"Lean.Widget.getInteractiveTermGoal", "$/lean/plainTermGoal"}:
            span = self.source.editor_range(result["range"])
            return {**result, "range": span} if span is not None else None
        return result


@dataclass(frozen=True)
class CodeActionRequest:
    """Only eager, current-document edits whose whole ranges can be mapped."""

    uri: str
    source: CheckedVersion

    @classmethod
    def prepare(cls, params: dict, state: CheckedVersion) -> tuple[CodeActionRequest, dict]:
        def lean_range(span):
            return {key: state.lean_position(span[key]) for key in ("start", "end")}

        context = params["context"]
        diagnostics = []
        for item in context["diagnostics"]:
            if item.get("message", "").startswith(("[术语导入] ", "[回归辅助模块] ")):
                continue
            diag = {**item, "range": lean_range(item["range"])}
            if "fullRange" in diag:
                diag["fullRange"] = lean_range(diag["fullRange"])
            # Related document diagnostics are not part of the source edit.
            diag.pop("relatedInformation", None)
            diagnostics.append(diag)
        return cls(params["textDocument"]["uri"], state), {
            **params, "range": lean_range(params["range"]),
            "context": {**context, "diagnostics": diagnostics},
        }

    def restore(self, result: list[dict] | None, _submitted: dict[str, CheckedVersion],
                current: dict[str, CheckedVersion]) -> list[dict]:
        if current.get(self.uri) != self.source or not result:
            return []

        def edits(items):
            values = []
            overlay = self.source.overlay
            boundaries = [overlay.insertion_line]
            if overlay.helper_lines:
                boundaries.append(overlay.helper_line)
            for item in items:
                span = item.get("range")
                if span is None or any(span["start"]["line"] < at <= span["end"]["line"] for at in boundaries):
                    return None
                mapped = self.source.editor_range(span)
                if mapped is None:
                    return None
                values.append({**item, "range": mapped})
            return values

        actions = []
        for item in result:
            if "command" in item or "edit" not in item:
                continue
            edit = dict(item["edit"])
            if "changes" in edit:
                if set(edit["changes"]) != {self.uri}:
                    continue
                mapped = edits(edit["changes"][self.uri])
                if mapped is None:
                    continue
                edit["changes"] = {self.uri: mapped}
            if "documentChanges" in edit:
                changed = []
                for change in edit["documentChanges"]:
                    doc = change.get("textDocument", {})
                    if (doc.get("uri") != self.uri or
                            doc.get("version") not in (None, self.source.lean_version)):
                        break
                    mapped = edits(change["edits"])
                    if mapped is None:
                        break
                    changed.append({**change, "textDocument": {
                        **doc, "version": self.source.editor_version,
                    }, "edits": mapped})
                else:
                    edit["documentChanges"] = changed
                    changed = None
                if changed is not None:
                    continue
            if not (edit.get("changes") or edit.get("documentChanges")):
                continue
            action = {**item, "edit": edit}
            action.pop("data", None)  # Lean includes generated coordinates even on eager actions.
            if "diagnostics" in action:
                action["diagnostics"] = self.source.editor_diagnostics(action["diagnostics"], self.uri)
            actions.append(action)
        return actions


@dataclass(frozen=True)
class SemanticTokensRequest:
    """Remap relative LSP token positions; never expose overlay-only token deltas."""

    uri: str
    source: CheckedVersion

    @classmethod
    def prepare(cls, method: str, params: dict, state: CheckedVersion
                ) -> tuple[SemanticTokensRequest, str, dict]:
        if method.endswith("/delta"):
            method = "textDocument/semanticTokens/full"
            params = {k: v for k, v in params.items() if k != "previousResultId"}
        if "range" in params:
            params = {**params, "range": {key: state.lean_position(params["range"][key])
                                         for key in ("start", "end")}}
        return cls(params["textDocument"]["uri"], state), method, params

    def restore(self, result: dict | None, _submitted: dict[str, CheckedVersion],
                current: dict[str, CheckedVersion]) -> dict | None:
        if current.get(self.uri) != self.source or result is None:
            return None
        data = result.get("data", [])
        if "edits" in result or len(data) % 5:
            return None
        mapped = []
        src_line = src_column = last_line = last_column = 0
        for offset in range(0, len(data), 5):
            delta, column, size, kind, modifiers = data[offset:offset + 5]
            src_line += delta
            src_column = column if delta else src_column + column
            line = self.source.overlay.source_line(src_line)
            if line is None:
                continue
            new_delta = line - last_line
            next_column = src_column if new_delta else src_column - last_column
            mapped.extend((new_delta, next_column, size, kind, modifiers))
            last_line, last_column = line, src_column
        return {"data": mapped}
