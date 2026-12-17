from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from generation import import_hierarchy
from sync_registry import (
    discover_cnlaw_modules,
    render_cnlaw_import_hierarchy,
    render_import_registry,
    run_sync,
    validate_semantics_reachability,
    strip_lean_comments_and_strings,
)


class ImportHierarchyTest(unittest.TestCase):
    def setUp(self):
        workspace = tempfile.TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        self.root = Path(workspace.name)

    def file(self, rel, text=""):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def test_aggregation_preserves_source_leaves_and_exclusions(self):
        self.file("CnLaw/Kernel/LegalModel.lean")
        self.file("CnLaw/Kernel/LegalModel/Attributes.lean", "import CnLaw.Kernel.LegalModel\n")
        self.file("CnLaw/Generated/Law.lean", "import CnLaw.Generated.Law.Part001\n")
        self.file("CnLaw/Generated/Law/Part001.lean")
        self.file("CnLaw/Semantics/Shared/Action.lean")
        self.file("CnLaw/Semantics/Shared/Advisory.lean", "-- @norm-verify-advisory\n")
        self.file("CnLaw/AxiomAudit.lean", "import CnLaw\n")
        flat = discover_cnlaw_modules(self.root)
        first = render_cnlaw_import_hierarchy(self.root)
        self.assertIn("import CnLaw.Kernel.All\n", first[self.root / "CnLaw.lean"])
        legal = first[self.root / "CnLaw/Kernel/All.lean"]
        self.assertIn("import CnLaw.Kernel.LegalModel\n", legal)
        self.assertIn("import CnLaw.Kernel.LegalModel.All\n", legal)
        self.assertNotIn(self.root / "CnLaw/Generated/Law/All.lean", first)
        self.assertNotIn("Advisory", "".join(first.values()))
        for path, text in first.items():
            self.file(path.relative_to(self.root), text)
        self.assertEqual(first, render_cnlaw_import_hierarchy(self.root))
        discovered = discover_cnlaw_modules(self.root)
        self.assertEqual(flat, [m for m in discovered if not m.endswith(".All")])

    def test_can_limit_aggregates_to_selected_directory_boundaries(self):
        self.file("CnLaw/Semantics/Shared/Actions/TiMing.lean")
        self.file("CnLaw/Semantics/Shared/Actions/TiYi.lean")
        self.file("CnLaw/Semantics/Constitution/StateOrgans.lean")
        plan = render_cnlaw_import_hierarchy(
            self.root, group_directory=lambda parts: len(parts) <= 3
        )
        self.assertNotIn(self.root / "CnLaw/Semantics/Shared/Actions/All.lean", plan)
        shared = plan[self.root / "CnLaw/Semantics/Shared/All.lean"]
        self.assertIn("import CnLaw.Semantics.Shared.Actions.TiMing\n", shared)
        self.assertIn("import CnLaw.Semantics.Shared.Actions.TiYi\n", shared)

    def test_sync_migrates_and_checks_actual_grouped_files(self):
        self.file("CnLaw/Kernel/A.lean")
        self.file("CnLaw/Semantics/Shared/Actions/TiMing.lean")
        self.assertEqual(0, run_sync(root=self.root, grouped_imports=True))
        self.assertEqual(0, run_sync(root=self.root, sync_imports=True, check=True))
        self.assertEqual(
            ["CnLaw.Semantics.Shared.Actions.TiMing"],
            validate_semantics_reachability(self.root, check_on_disk=True),
        )
        aggregate = self.file(
            "CnLaw/Semantics/Shared/All.lean", import_hierarchy.render_imports(())
        )
        with self.assertRaisesRegex(ValueError, r"stale import registry.*All.lean"):
            validate_semantics_reachability(self.root, check_on_disk=True)
        self.assertEqual(1, run_sync(root=self.root, sync_imports=True, check=True))
        self.assertNotIn("TiMing", aggregate.read_text(encoding="utf-8"))
        self.assertEqual(0, run_sync(root=self.root, sync_imports=True))
        self.assertIn("TiMing", aggregate.read_text(encoding="utf-8"))

    def test_handwritten_or_case_variant_aggregate_is_not_replaced(self):
        self.file("CnLaw/Kernel/LegalModel.lean")
        for spelling in ("All", "all"):
            with self.subTest(spelling=spelling):
                reserved = self.file(f"CnLaw/Kernel/{spelling}.lean", "def original := 1\n")
                with self.assertRaisesRegex(ValueError, "Reserved aggregate"):
                    render_cnlaw_import_hierarchy(self.root)
                self.assertEqual(reserved.read_text(encoding="utf-8"), "def original := 1\n")
                reserved.unlink()

    def test_graph_rejects_omitted_direct_leaf_even_if_loaded_indirectly(self):
        self.file("CnLaw/Kernel/A.lean", "import CnLaw.Kernel.B\n")
        self.file("CnLaw/Kernel/B.lean")
        leaves = discover_cnlaw_modules(self.root)
        graph = import_hierarchy.plan_imports(self.root, leaves)
        graph["CnLaw.Kernel.All"] = ("CnLaw.Kernel.A",)
        with self.assertRaisesRegex(ValueError, "missing=.*Kernel.B"):
            import_hierarchy.validate_imports(
                self.root, leaves, graph, strip_lean_comments_and_strings
            )

    def test_cycle_through_handwritten_module_rejected(self):
        self.file("CnLaw/Kernel/A.lean", "module\npublic import CnLaw.Kernel.All\n")
        with self.assertRaisesRegex(ValueError, r"Kernel.All -> CnLaw.Kernel.A -> CnLaw.Kernel.All"):
            render_cnlaw_import_hierarchy(self.root)

    def test_unreachable_aggregate_rejected(self):
        self.file("CnLaw/Kernel/A.lean")
        leaves = discover_cnlaw_modules(self.root)
        graph = import_hierarchy.plan_imports(self.root, leaves)
        graph["CnLaw.Kernel.Orphan.All"] = ()
        with self.assertRaisesRegex(ValueError, r"unreachable aggregates=\['CnLaw.Kernel.Orphan.All'\]"):
            import_hierarchy.validate_imports(
                self.root, leaves, graph, strip_lean_comments_and_strings
            )


    def export_file(self, directory, imports):
        return self.file(f"{directory}/Exports.lean", import_hierarchy.EXPORT_MARKER + "\n" + imports)

    def test_opt_in_exports_at_three_depths_leave_legacy_registry_byte_identical(self):
        domain = "CnLaw/Semantics/Shared"
        self.file(f"{domain}/Deep/Deeper/Public.lean")
        self.file(f"{domain}/Deep/Deeper/Internal.lean")
        self.file(f"{domain}/Direct.lean")
        baseline = render_import_registry(self.root, grouped=True)
        self.export_file(f"{domain}/Deep/Deeper", "import CnLaw.Semantics.Shared.Deep.Deeper.Public\n")
        self.export_file(f"{domain}/Deep", "import CnLaw.Semantics.Shared.Deep.Deeper.Exports\n")
        self.export_file(domain, "module\npublic import CnLaw.Semantics.Shared.Deep.Exports\n")
        self.assertEqual(baseline, render_import_registry(self.root, grouped=True))
        self.assertNotIn("Exports", "\n".join(discover_cnlaw_modules(self.root)))
        self.assertEqual(0, run_sync(root=self.root, grouped_imports=True))
        self.assertEqual(0, run_sync(root=self.root, sync_imports=True, check=True))

    def test_new_leaf_is_auto_registered_without_editing_selective_facade(self):
        self.file("CnLaw/Kernel/A.lean")
        facade = self.export_file("CnLaw/Kernel", "import CnLaw.Kernel.A\n")
        initial = facade.read_text(encoding="utf-8")
        self.assertEqual(0, run_sync(root=self.root, grouped_imports=True))
        self.file("CnLaw/Kernel/B.lean")
        self.assertEqual(1, run_sync(root=self.root, sync_imports=True, check=True))
        self.assertEqual(0, run_sync(root=self.root, sync_imports=True))
        self.assertIn("import CnLaw.Kernel.B", (self.root / "CnLaw/Kernel/All.lean").read_text())
        self.assertEqual(initial, facade.read_text(encoding="utf-8"))

    def test_selective_facade_reports_missing_duplicate_and_skipped_levels(self):
        self.file("CnLaw/Kernel/A.lean")
        self.file("CnLaw/Kernel/Deep/B.lean")
        for imports, error in (
            ("import CnLaw.Kernel.Missing\n", "not a direct module"),
            ("import CnLaw.Kernel.A\nimport CnLaw.Kernel.A\n", "duplicate directory export"),
            ("import CnLaw.Kernel.Deep.B\n", "not a direct module"),
            ("import CnLaw.Kernel.Deep.Exports\n", "not a direct module"),
            ("module\nimport CnLaw.Kernel.A\n", "expected 'public import'"),
        ):
            with self.subTest(imports=imports):
                self.export_file("CnLaw/Kernel", imports)
                with self.assertRaisesRegex(ValueError, error):
                    render_import_registry(self.root, grouped=True)

    def test_selective_facade_detects_cycle_even_without_legacy_caller(self):
        self.file("CnLaw/Kernel/A.lean", "import CnLaw.Kernel.Exports\n")
        self.export_file("CnLaw/Kernel", "import CnLaw.Kernel.A\n")
        with self.assertRaisesRegex(ValueError, "Lean import cycle"):
            render_import_registry(self.root, grouped=True)

    def test_existing_unmarked_exports_module_still_uses_legacy_path(self):
        self.file("CnLaw/Kernel/Exports.lean", "def oldEntry := 1\n")
        graph = render_import_registry(self.root, grouped=True)
        self.assertIn("import CnLaw.Kernel.Exports", graph[self.root / "CnLaw/Kernel/All.lean"])
