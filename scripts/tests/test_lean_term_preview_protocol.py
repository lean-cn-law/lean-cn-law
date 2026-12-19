import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_term_import_cycles import PreviewBuffer
from lean_term_preview_protocol import CheckedVersion, NavigationRequest, apply_editor_changes, offset_at_utf16


def span(line):
    return {key: {"line": line, "character": 0} for key in ("start", "end")}


class PreviewProtocolTests(unittest.TestCase):
    def test_incremental_edits_use_utf16(self):
        original = "甲𠀀乙\r\n第二行"
        change = {"range": {"start": {"line": 0, "character": 1},
                            "end": {"line": 0, "character": 3}}, "text": "中"}
        self.assertEqual(apply_editor_changes(original, [change]), "甲中乙\r\n第二行")
        with self.assertRaisesRegex(ValueError, "surrogate"):
            offset_at_utf16(original, 0, 2)

    def test_stale_or_generated_diagnostics_do_not_replace_source_errors(self):
        checked = CheckedVersion(3, 8, PreviewBuffer("-- comment\nimport A\nbody", 1, 1))
        self.assertIsNone(checked.remap_diagnostics({"version": 7, "diagnostics": []}))
        result = checked.remap_diagnostics({"version": 8, "diagnostics": [
            {"range": span(2), "message": "real error"},
            {"range": span(1), "message": "module cannot be loaded"},
        ]})
        self.assertEqual(result["version"], 3)
        self.assertEqual(result["diagnostics"][0]["range"], span(1))
        self.assertEqual(result["diagnostics"][1]["message"], "[术语导入] module cannot be loaded")
        self.assertEqual(checked.lean_position({"line": 1, "character": 4}), {"line": 2, "character": 4})

    def test_maps_lean_full_range_and_only_same_file_related_locations(self):
        uri = "file:///Consumer.lean"
        provider = "file:///Provider.lean"
        checked = CheckedVersion(9, 12, PreviewBuffer("import Provider\nbody", 0, 1))
        result = checked.remap_diagnostics({"uri": uri, "version": 12, "diagnostics": [{
            "message": "mismatch", "range": span(1), "fullRange": span(2),
            "relatedInformation": [
                {"location": {"uri": uri, "range": span(1)}, "message": "consumer"},
                {"location": {"uri": provider, "range": span(8)}, "message": "provider"},
            ],
        }]})
        data = result["diagnostics"][0]
        self.assertEqual(data["range"], span(0))
        self.assertEqual(data["fullRange"], span(1))
        self.assertEqual(data["relatedInformation"][0]["location"]["range"], span(0))
        self.assertEqual(data["relatedInformation"][1]["location"]["range"], span(8))

    def test_definition_maps_source_and_live_target_but_leaves_disk_target_alone(self):
        uri = "file:///Consumer.lean"
        live = "file:///OtherConsumer.lean"
        disk = "file:///Provider.lean"
        state = CheckedVersion(3, 8, PreviewBuffer("import A\nsource", 0, 1))
        target = CheckedVersion(3, 8, PreviewBuffer("import A\nimport B\ntarget", 0, 2))
        checked = {uri: state, live: target}
        request, params = NavigationRequest.prepare("textDocument/definition", {
            "textDocument": {"uri": uri}, "position": {"line": 0, "character": 6},
        }, checked)
        self.assertEqual(params["position"], {"line": 1, "character": 6})
        evidence = [
            {"targetUri": live, "targetRange": span(2), "targetSelectionRange": span(2),
             "originSelectionRange": span(1)},
            {"uri": disk, "range": span(9)},
        ]
        mapped = request.restore(evidence, checked, checked)
        self.assertEqual(mapped[0]["targetRange"], span(0))
        self.assertEqual(mapped[0]["targetSelectionRange"], span(0))
        self.assertEqual(mapped[0]["originSelectionRange"], span(0))
        self.assertEqual(mapped[1], evidence[1])
        advanced = CheckedVersion(4, 9, target.overlay)
        self.assertEqual(request.restore(evidence, checked, {uri: state, live: advanced}),
                         evidence[1:])
        self.assertIsNone(request.restore(evidence, checked, {uri: advanced, live: target}))

    def test_hover_and_generated_location(self):
        uri = "file:///Consumer.lean"
        state = CheckedVersion(3, 8, PreviewBuffer("import A\nsource", 0, 1))
        checked = {uri: state}
        position = {"textDocument": {"uri": uri}, "position": {"line": 0, "character": 0}}
        request, _ = NavigationRequest.prepare("textDocument/hover", position, checked)
        self.assertEqual(request.restore({"contents": "Nat", "range": span(1)}, checked, checked),
                         {"contents": "Nat", "range": span(0)})
        request, _ = NavigationRequest.prepare("textDocument/definition", position, checked)
        self.assertEqual(request.restore([{"uri": uri, "range": span(0)}], checked, checked), [])
