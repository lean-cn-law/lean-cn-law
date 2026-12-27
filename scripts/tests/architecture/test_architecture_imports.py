from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from verification.check_architecture_imports import (
    check_imports, module_roles, read_graph, require_generic_imports,
    require_lean_semantics_sources, require_production_test_boundary, require_repository_test_imports,
    require_test_layout, require_syntax_runtime_boundary, require_canonical_kernel_imports,
    deprecated_kernel_modules, require_main_kernel_paths,
)


class ArchitectureImports(unittest.TestCase):
    def test_generated_data_is_outside_the_formalized_tree(self):
        generated = "CnLaw.Generated.Sample"
        graph = {"Old": {generated}, "Article": {"Kernel"}, "Kernel": {"CnLaw.GeneratedExamples"}}
        self.assertEqual(check_imports(graph, {"Article"}, {"Old"}), (1, 0))
        for owner in ("Article", "Kernel"):
            with self.subTest(owner=owner), self.assertRaisesRegex(
                    ValueError, "Generated dependency: Article → .*CnLaw.Generated.Sample"):
                check_imports({**graph, owner: {generated}}, {"Article"}, {"Old"})

    def test_model_comments_and_type_only_dependencies(self):
        law = Path("CnLaw/Semantics/Example/Article.lean")
        self.assertEqual(module_roles(law, "-- formalized_article example\n@[simp] def outside := 1"),
                         (False, True))
        self.assertEqual(module_roles(law, "formalized_article example where"), (True, False))
        self.assertEqual(module_roles(law, 'structure Evidence where\n  key : Nat'),
                         (False, True))
        for declaration in ["inductive Action where | delegate", "class Authority where\n  owner : Nat"]:
            self.assertEqual(module_roles(law, declaration), (False, True))
            self.assertEqual(module_roles(Path("CnLaw/Kernel/Example.lean"), declaration),
                             (False, False))

    def test_semantics_rejects_python_verifiers(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            moved = root / "CnLaw/Semantics/Example/Tests/Sources/check.py"
            moved.parent.mkdir(parents=True)
            moved.write_text("print('test')", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, r"Example/Tests/Sources/check\.py"):
                require_lean_semantics_sources(root)
            shared = root / "scripts/verification/check.py"
            shared.parent.mkdir(parents=True)
            moved.rename(shared)
            require_lean_semantics_sources(root)

    def test_only_new_tests_must_follow_the_directory_boundary(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            old = root / "tests/semantics/Historical.lean"
            old.parent.mkdir(parents=True)
            old.write_text("import Init\n", encoding="utf8")
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.org",
                            "commit", "-qm", "Fixture baseline"], cwd=root, check=True)
            allowed = root / "tests/fixtures/authoring/syntax/Example.lean"
            allowed.parent.mkdir(parents=True)
            allowed.write_text("import Init\n", encoding="utf8")
            require_test_layout("HEAD", root)
            added = old.with_name("New.lean")
            added.write_text("import Init\n", encoding="utf8")
            with self.assertRaisesRegex(ValueError, r"tests/semantics/New\.lean"):
                require_test_layout("HEAD", root)

    def test_generic_lean_tools_and_tests_cannot_import_any_law_module(self):
        fixtures = "tests.semantics.ExactText"
        syntax = "CnLaw.Kernel.Syntax.Article"
        law = "CnLaw.Semantics.FutureLaw.Article"
        graph = {fixtures: {syntax}, syntax: set()}
        require_generic_imports(graph, {fixtures})
        graph[syntax].add(law)
        with self.assertRaisesRegex(ValueError, f"{fixtures}.*{syntax}.*{law}"):
            require_generic_imports(graph, {fixtures})

    def test_runtime_syntax_must_not_reach_authoring(self):
        tree = "CnLaw.Kernel.Syntax.Tree.Core"
        query = "CnLaw.Kernel.Syntax.Query.Effects"
        compiler = "CnLaw.Kernel.Syntax.Compiler.Command"
        entry = "CnLaw.Kernel.Syntax.Article"
        graph = {tree: set(), query: {tree}, compiler: {query}, entry: {compiler}}
        require_syntax_runtime_boundary(graph)
        with self.assertRaisesRegex(ValueError, "Runtime syntax imports authoring"):
            require_syntax_runtime_boundary({**graph, "CnLaw.Kernel.Logic.FactStatus": {compiler}})
        for target in (compiler, entry):
            with self.subTest(target=target), self.assertRaisesRegex(ValueError, "Runtime syntax imports authoring"):
                require_syntax_runtime_boundary({**graph, tree: {target}})
        with self.assertRaisesRegex(ValueError, "Runtime syntax imports authoring"):
            require_syntax_runtime_boundary({**graph, tree: {"Bridge"}, "Bridge": {entry}})

    def test_authoring_compiler_does_not_import_runtime_case_adapters(self):
        prefix = "CnLaw.Kernel.Syntax.Query.SourceQueries"
        geometry = prefix + ".RelationFrames"
        cases = prefix + ".FutureCaseAdapter"
        quantifiers = "CnLaw.Kernel.Syntax.Query.Quantifiers"
        compiler = "CnLaw.Kernel.Syntax.Compiler.Command"
        entry = "CnLaw.Kernel.Syntax.Article"
        author = "CnLaw.Semantics.Sample"
        graph = {geometry: set(), cases: {geometry}, quantifiers: {geometry},
                 compiler: {geometry}, entry: {compiler}, author: {entry, cases}}
        require_syntax_runtime_boundary(graph)
        for target in (cases, quantifiers, prefix):
            with self.subTest(target=target), self.assertRaisesRegex(
                    ValueError, "Authoring compiler imports runtime-only case queries"):
                require_syntax_runtime_boundary({**graph, compiler: {"Bridge"}, "Bridge": {target}})

    def test_canonical_kernel_cannot_reach_a_deprecated_entry(self):
        shim, model, compiler = ("CnLaw.Kernel.Old", "CnLaw.Kernel.Normative.Model", "CnLaw.Kernel.Syntax.Compiler.Command")
        graph = {shim: {model}, model: set(), compiler: {model}, "OldLaw": {shim}}
        require_canonical_kernel_imports(graph, {shim})
        for bad in ({**graph, model: {shim}}, {**graph, compiler: {"Bridge"}, "Bridge": {shim}}):
            with self.assertRaisesRegex(ValueError, "Canonical kernel imports deprecated entry"):
                require_canonical_kernel_imports(bad, {shim})

    def test_deprecated_entry_is_detected_from_source_not_a_list(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            legacy = Path("CnLaw/Kernel/Old.lean")
            model = Path("CnLaw/Kernel/New.lean")
            (root / legacy).parent.mkdir(parents=True)
            (root / legacy).write_text('import CnLaw.Kernel.New\n\ndeprecated_module "Use New"\n')
            (root / model).write_text('-- deprecated_module "not an attribute"\ndef model := 1\n')
            self.assertEqual(deprecated_kernel_modules(root, [legacy, model]), {"CnLaw.Kernel.Old"})

    def test_moved_main_entry_still_imports_the_actual_public_declaration(self):
        repo = Path(__file__).resolve().parents[3]
        modules = (("CnLaw.Kernel.Norm", True), ("CnLaw.Kernel.Normative.Norm", False))
        subprocess.run(["lake", "build", *(module for module, _ in modules)], cwd=repo, check=True)
        for module, deprecated in modules:
            with self.subTest(module=module), tempfile.TemporaryDirectory() as folder:
                # Module-deprecation diagnostics are part of compilation of a
                # source file; stdin does not run the same import linter.
                source = Path(folder) / "ImportProbe.lean"
                source.write_text(f"import {module}\n#check CnLaw.NKind.duty\n", encoding="utf-8")
                result = subprocess.run(["lake", "env", "lean", str(source)], cwd=repo,
                                        text=True, capture_output=True)
                output = result.stdout + result.stderr
                self.assertEqual(result.returncode, 0, output)
                self.assertIn("CnLaw.NKind.duty : CnLaw.NKind", output)
                self.assertEqual("has been deprecated" in output, deprecated, output)
                if deprecated:
                    self.assertIn("Use CnLaw.Kernel.Normative.Norm instead", output)

    def test_repository_test_edges_do_not_enter_formalized_semantics(self):
        fixture = "tests.semantics.Example"
        helper = "CnLaw.Semantics.Example.Tests.Helper"
        old = "CnLaw.Semantics.Legacy"
        modern = "CnLaw.Semantics.Formalized"
        graph = {fixture: {old}, old: {modern}, helper: {modern}, modern: set()}
        tests = {fixture, helper}
        require_repository_test_imports(graph, {fixture}, tests, {modern})
        graph[fixture] = {helper}
        with self.assertRaisesRegex(ValueError, f"{fixture}.*{helper}.*{modern}"):
            require_repository_test_imports(graph, {fixture}, tests, {modern})
        graph[fixture] = {modern}
        with self.assertRaisesRegex(ValueError, f"{fixture}.*{modern}"):
            require_repository_test_imports(graph, {fixture}, tests, {modern})

    def test_even_an_unregistered_formalized_article_cannot_reach_test_code(self):
        article = "CnLaw.Semantics.Example.Article"
        shared = "CnLaw.Kernel.Shared"
        law_test = "CnLaw.Semantics.Example.Tests.Syntax.Scope"
        generic_test = "tests.semantics.Example"
        graph = {"CnLaw": set(), article: {shared}, shared: set()}
        require_production_test_boundary(graph, {article})
        for imported in (law_test, law_test.replace(".Tests.", ".Test."), generic_test):
            with self.subTest(imported=imported):
                graph[shared] = {imported}
                with self.assertRaisesRegex(ValueError, f"{article}.*{shared}.*{imported}"):
                    require_production_test_boundary(graph, {article})

    def test_legacy_import_cannot_be_hidden_in_a_shared_module(self):
        graph = {"Article": {"Shared", "Types"}, "Shared": {"Older"}, "Types": set(), "Older": set()}
        with self.assertRaisesRegex(ValueError, r"Legacy dependency: Article.*Shared.*Older"):
            check_imports(graph, {"Article"}, {"Older"})

        graph["Shared"] = set()
        self.assertEqual(check_imports(graph, {"Article"}, {"Older"}), (1, 0))

    def test_a_removed_direct_import_cannot_be_reintroduced(self):
        graph = {"Article": {"Shared"}, "Shared": set(), "Older": set()}
        modern, legacy = {"Article"}, {"Older"}
        self.assertEqual(check_imports(graph, modern, legacy), (1, 0))
        graph["Article"].add("Older")
        with self.assertRaisesRegex(ValueError, r"Direct legacy import: Article.*Older"):
            check_imports(graph, modern, legacy)

    def test_source_graph_rejects_reverse_path_to_compatibility(self):
        article = Path("CnLaw/Semantics/Example/Article.lean")
        compatibility = article.with_name("Compatibility.lean")
        helper = Path("CnLaw/Kernel/Syntax/ExampleHelper.lean")
        files = [article, compatibility, helper]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for path in files:
                (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / article).write_text(
                "import CnLaw.Kernel.Syntax.ExampleHelper\nformalized_article sample where\n",
                encoding="utf8",
            )
            (root / compatibility).write_text(
                "import CnLaw.Semantics.Example.Article\ndef old := 1\n",
                encoding="utf8",
            )
            (root / helper).write_text("import Init\n", encoding="utf8")
            self.assertEqual(check_imports(*read_graph(root, files)), (1, 0))
            (root / helper).write_text(
                "import CnLaw.Semantics.Example.Compatibility\n", encoding="utf8",
            )
            with self.assertRaisesRegex(
                ValueError, r"Legacy dependency: .*Article.*ExampleHelper.*Compatibility",
            ):
                check_imports(*read_graph(root, files))

            (root / compatibility).write_text(
                "inductive Office where | chair | member\n", encoding="utf8",
            )
            with self.assertRaisesRegex(ValueError, r"Legacy dependency: .*Article.*ExampleHelper.*Compatibility"):
                check_imports(*read_graph(root, files))

    def test_formalized_module_cannot_lose_its_tree(self):
        graph = {"Article": set()}
        with self.assertRaisesRegex(ValueError, "has lost its authored tree"):
            check_imports(graph, set(), {"Article"}, {"Article"})
