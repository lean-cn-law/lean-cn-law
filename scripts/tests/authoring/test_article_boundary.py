"""Author and CI boundary for production article commands."""
import sys
from contextlib import redirect_stderr
from io import StringIO
from unittest.mock import patch
import os
import json
import subprocess
import tempfile
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "verification"))
from verification.article_boundary import ROOT, fingerprint, violations, outside_commands
from verification import check_article_style
from verification.article_layer_advisory import render_layer, run_article_layer_parser, strip_generated_layer_comments, TAG

CHAPTER = "CnLaw/Semantics/ExampleLaw/1-Intro/"


def build_fixture_imports(source: str, *additional: str) -> None:
    """Do not rely on another test or a broad compiler import warming this fixture."""
    from semantic_mutation_check import direct_imports
    targets = sorted(direct_imports(source) | set(additional))
    if not targets:
        raise RuntimeError("No imports found for authoring fixture")
    subprocess.run(["lake", "build", *targets], cwd=ROOT, check=True)


class ArticleBoundary(unittest.TestCase):
    def test_retained_fixture_prerequisites_follow_actual_imports(self):
        source = (ROOT / "tests/fixtures/authoring/editions/RetainedWindows.lean").read_text(encoding="utf-8")
        header = source.split("namespace IndexShadow", 1)[0]
        with patch.object(subprocess, "run") as run:
            build_fixture_imports(header, "CnLawNormVerify.Discovery", "CnLaw.Kernel.Syntax.Article")
        run.assert_called_once_with(["lake", "build",
            "CnLaw.Kernel.Syntax.Article", "CnLaw.Kernel.Syntax.Reference.Selected",
            "CnLaw.Kernel.Syntax.Source.EditionRegistry", "CnLaw.Kernel.Syntax.Tree.Nominal",
            "CnLawNormVerify.Discovery"], cwd=ROOT, check=True)
        with patch.object(subprocess, "run") as run:
            with self.assertRaisesRegex(RuntimeError, "No imports found"):
                build_fixture_imports("-- import CnLaw.Missing\n")
            run.assert_not_called()

    def test_label_follows_its_own_header(self):
        header = "    | NOUN as members"
        short = TAG + "phrase｜A & B"
        long = TAG + "phrase｜" + "並" * 55
        self.assertEqual(render_layer(header, short), f"{header}  {short}\n")
        self.assertEqual(render_layer(header + "  " + short, long),
                         f"{header}\n      {long}\n")
        annotated = header + " -- keep this"
        self.assertEqual(render_layer(annotated, short), f"{annotated}\n      {short}\n")
        quoted = f'    | S rule source 1 "{TAG}"'
        self.assertEqual(render_layer(quoted, short), f"{quoted}\n      {short}\n")

    def test_remove_only_actual_generated_line_comments(self):
        kept = [
            f'def quoted := "{TAG} not a comment"\n',
            f'def raw := r#"{TAG} not a comment"#\n',
            f'def «{TAG} quoted» := 1\n',
            f'/- outer\n  {TAG} not a line comment\n/- nested -/ -/\n',
            f'-- ordinary comment containing {TAG} text\n',
        ]
        source = "".join(kept) + f'| S node  {TAG}句子｜文字\n  {TAG}短语｜文字\n'
        self.assertEqual(strip_generated_layer_comments(source), "".join(kept) + '| S node\n')
        self.assertEqual(strip_generated_layer_comments(f'| S node  {TAG}句子｜文字\r\n'),
                         '| S node\r\n')
        self.assertEqual(strip_generated_layer_comments(f'  {TAG}句子｜文字'), "")

    def test_generated_labels_are_read_only_unless_explicitly_requested(self):
        from contextlib import redirect_stdout
        from verification import article_layer_advisory as advisory
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Demo.lean"
            original = "formalized_article demo where\n  | S sample\n"
            path.write_text(original, encoding="utf8")
            data = {str(path.resolve()): [{"start": 1, "end": 2, "layers": [
                {"line": 2, "role": "句子", "quotation": "法条原文"}
            ]}]}
            parsed = subprocess.CompletedProcess([], 0, stdout=json.dumps(data), stderr="")
            for flags in ([], ["--preview-labels"]):
                with (patch.object(advisory, "run_article_layer_parser", return_value=parsed),
                      patch.object(sys, "argv", ["article_layer_advisory.py", *flags, str(path)]),
                      redirect_stdout(StringIO()) as output):
                    advisory.main()
                self.assertEqual(path.read_text("utf8"), original)
                self.assertNotIn("原文标注缺失或过时", output.getvalue())
                self.assertEqual("句子｜法条原文" in output.getvalue(), bool(flags))
            with (patch.object(advisory, "run_article_layer_parser", return_value=parsed),
                  patch.object(sys, "argv", ["article_layer_advisory.py", "--fix", str(path)]),
                  redirect_stdout(StringIO())):
                advisory.main()
            self.assertIn(TAG + "句子｜法条原文", path.read_text("utf8"))

    def test_syntax_inventory_distinguishes_parsed_forms_from_text(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            article = root / "Sample.lean"
            article.write_text(
                'import CnLaw.Kernel.Syntax.Article\n'
                '-- | NOUN "not syntax"\n'
                'formalized_article demo where\n'
                '  | S sample source 1 "1"\n'
                '    | NOUN "articleOpaqueLine"\n',
                encoding="utf8",
            )
            manifest = root / "files.txt"
            manifest.write_text(str(article), encoding="utf8")
            parsed = run_article_layer_parser(manifest, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stdout + parsed.stderr)
            doc = json.loads(parsed.stdout)[str(article)]
            self.assertFalse(doc["parseError"])
            rows = doc["syntaxUsage"]
            self.assertEqual([row["line"] for row in rows
                              if row["kind"] == "CnLaw.Syntax.articleWrittenLeaf"], [5])
            self.assertFalse(any(row["kind"].endswith("articleOpaqueLine") for row in rows))
            self.assertFalse(any(row["line"] == 2 for row in rows))

    def test_malformed_article_is_not_walked_and_valid_neighbors_are_unchanged(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            good = root / "Good.lean"
            bad = root / "Bad.lean"
            good.write_text(
                'import CnLaw.Kernel.Syntax.Article\n'
                'formalized_article demo where\n'
                '  | S sample source 1 "1"\n'
                '    | NOUN "甲"\n', encoding="utf8")
            bad.write_text(
                'import CnLaw.Kernel.Syntax.Article\n'
                'formalized_article demo where\n'
                '  | S sample source 1 "1"\n'
                '    | NOUN "甲" => model local : ObjectId := ⟨"x"⟩\n',
                encoding="utf8")
            manifest = root / "files.txt"
            for style in (False, True):
                manifest.write_text(str(good), encoding="utf8")
                before = run_article_layer_parser(manifest, os.environ, include_style=style)
                self.assertEqual(before.returncode, 0, before.stdout + before.stderr)
                valid = json.loads(before.stdout)[str(good)]
                manifest.write_text(f"{bad}\n{good}", encoding="utf8")
                mixed = run_article_layer_parser(manifest, os.environ, include_style=style)
                self.assertEqual(mixed.returncode, 0, mixed.stdout + mixed.stderr)
                data = json.loads(mixed.stdout)
                self.assertEqual(data[str(good)], valid)
                failed = data[str(bad)]
                self.assertTrue(failed["parseError"])
                self.assertTrue(failed["diagnostics"])
                for field in ("articles", "style", "modelInventory", "syntaxUsage", "modelAdvisories"):
                    self.assertEqual(failed[field], [])

    def test_baseline_collection_normalization_stays_in_headers(self):
        source = (
            b"  | NOUN .adjunction through .enacted2020 collect members\n"
            b'  | NOUN "collect members"\n'
            b"-- | NOUN collect members\n"
            b"def collect members := members\n"
        )
        expected = source.replace(b"through .enacted2020 collect", b"through .enacted2020 as     ")
        self.assertEqual(check_article_style.normalize_baseline_authoring(source), expected)

    def test_deprecated_kernel_import_is_rejected_for_authors(self):
        from check_article_style import deprecation_errors

        with tempfile.TemporaryDirectory() as directory:
            fixture = Path(directory) / "KernelImport.lean"
            fixture.write_text("import CnLaw.Kernel.RulePair\n", encoding="utf-8")
            findings = deprecation_errors("Example.lean", fixture, os.environ)
            self.assertTrue(any("CnLaw.Kernel.Normative.RulePair" in entry for entry in findings))

            fixture.write_text("import CnLaw.Kernel.Normative.RulePair\n", encoding="utf-8")
            self.assertEqual(deprecation_errors("Example.lean", fixture, os.environ), [])

    def test_typed_query_alias_cannot_escape_existing_gate(self):
        # Exercise the actual static author command. An existing Lean name
        # with a function type is not a registered closed payload. The same
        # spelling with genuine static data is accepted by the same gate.
        source = r'''import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects
abbrev RealTree := Program Label Bindings
def rawQuery (_ : Nat) (_ : RealTree) : ObjectId := ⟨"fixture.a"⟩
edition_family for registered "fixture-typed-model" titled "Fixture" where
  enacted ("2020-01-01", 20200101)
formalized_article audit retained_from .enacted2020 where
  | S sentence source 1 "1"
    | NOUN "A" => model queryAlias := rawQuery => { explanation := "test" }
'''
        with tempfile.TemporaryDirectory() as folder:
            candidate = Path(folder) / "TypedModel.lean"
            candidate.write_text(source, encoding="utf-8", newline="\n")
            failures = check_article_style.deprecation_errors("TypedModel.lean", candidate, os.environ)
            command_line = source[:source.index("formalized_article audit")].count("\n") + 1
            operand_byte = source.encode("utf-8").index(b"rawQuery =>")
            self.assertEqual(failures, [f"TypedModel.lean:{command_line}: "
                f"at byte (some {operand_byte}): sentence.queryAlias: unregistered name"])
            # Control for a mere typo: preserve the referenced spelling and
            # bind it to an actual closed ObjectId, while keeping the original
            # inline literal control in the same accepted author command.
            valid = source.replace('def rawQuery (_ : Nat) (_ : RealTree) : ObjectId',
                'def rawQuery : ObjectId').replace('model queryAlias := rawQuery',
                'model queryAlias : ObjectId := rawQuery')
            valid += '    | NOUN "B" => model plain : ObjectId := ⟨"fixture.a"⟩ => { explanation := "test" }\n'
            candidate.write_text(valid, encoding="utf-8", newline="\n")
            self.assertEqual(check_article_style.deprecation_errors("TypedModel.lean", candidate, os.environ), [])

    def test_collection_link_stays_on_its_direct_parent(self):
        fixture = ROOT / "tests/fixtures/authoring/syntax/AuthorMinimalArticle.lean"
        original = fixture.read_text(encoding="utf8")
        def declaration(name, stop):
            start = original.index(f"formalized_article {name} ")
            return original[start:original.index(stop, start)]
        group = declaration("collectionExample", "\n-- STATIC-BOUNDARY-END collectionExample")
        reviewed = declaration("reviewedExample", "\n-- STATIC-BOUNDARY-END reviewedExample")
        # The static source has an actual direct conjunction, not an eagerly
        # generated collection binding. Keep explicit lexical references distinct.
        header = r'''import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.Changes
import CnLaw.Kernel.Syntax.Source.EditionRegistry
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects
namespace FixtureCheck
edition_family for registered "fixture-author-minimal" titled "Minimal fixture" where
  enacted ("2020-01-01", 20200101)
'''
        checks = r'''private def directGroup (a : Article Edition Label Bindings) (word : String) : Bool :=
  (show Option Bool from do
    let [s] := a.sentences | none
    let t ← (a.plan s >>= (·.treeAt .enacted2020)).toOption
    let ids := (List.range t.index.nodes.size).filter fun id =>
      (t.index.nodes[id]?).any (fun node => node.row.shape == .token word)
    let [id] := ids | none
    let [parent] := t.index.nodes.toList.filter (·.children.contains id) | none
    let [left,link,right] := parent.children | none
    let l ← t.index.nodes[left]?
    let c ← t.index.nodes[link]?
    let r ← t.index.nodes[right]?
    return link == id && parent.row.grammar.category == .lex .NOUN &&
      l.row.shape == .token "A" && c.row.shape == .token word &&
      c.row.grammar.references.isEmpty && r.row.shape == .token "B" &&
      r.row.grammar.dependency == some .conj).getD false
#guard directGroup collectionExample "&"
#guard directGroup reviewedExample "+"
#guard (collectionExample.sentences.flatMap (·.rows)).any fun row =>
  row.row.shape == .token "or" && row.row.grammar.references == [.term `grouped.first]
end FixtureCheck
'''
        source = header + group + "\n" + reviewed + "\n" + checks
        build_fixture_imports(source)
        marker = '      | CCONJ "&"'
        with tempfile.TemporaryDirectory() as folder:
            candidate = Path(folder) / "Link.lean"
            def compile_fixture(text):
                candidate.write_text(text, encoding="utf8")
                return subprocess.run(["lake", "env", "lean", str(candidate)], cwd=ROOT,
                                      capture_output=True, text=True)
            for named in ["| NOUN as members", "| NOUN"]:
                positive = compile_fixture(source.replace("| NOUN as members", named))
                self.assertEqual(positive.returncode, 0, positive.stdout + positive.stderr)
            for invalid in [source.replace(marker, marker + '\n      | NOUN "head"'),
                            source.replace(marker, '      | NOUN .adjunction\n  ' + marker),
                            source.replace('      | CCONJ "+", { explanation := "Together." }',
                                           '      | NOUN .adjunction\n        | CCONJ "+", { explanation := "Together." }')]:
                self.assertNotEqual(invalid, source)
                result = compile_fixture(invalid)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertTrue(any(msg in result.stdout + result.stderr for msg in
                    ("directGroup", "expected a direct conjunct", "expected one initial member")),
                    result.stdout + result.stderr)
            candidate.write_text(source.replace("| NOUN as members", "| NOUN as members as other"), encoding="utf8")
            report = subprocess.run([sys.executable, "scripts/verification/article_layer_advisory.py",
                                     "--bindings", str(candidate)], cwd=ROOT, text=True,
                                    capture_output=True, check=True)
            self.assertIn("[CCONJ] &", report.stdout)

    def test_modifier_does_not_borrow_an_ancestor_attachment(self):
        original = (ROOT / "tests/fixtures/authoring/syntax/AuthorMinimalArticle.lean").read_text(encoding="utf8")
        marker = '        | ADP "of"'
        start = original.index("formalized_article modifierExample ")
        end = original.index("\n-- STATIC-BOUNDARY-END modifierExample", start)
        article = original[start:end]
        # The selected source index retains the head, its local attachment,
        # and actual identity at both occurrences; no materialized model field.
        header = r'''import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.Changes
import CnLaw.Kernel.Syntax.Source.EditionRegistry
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects
namespace FixtureCheck
edition_family for registered "fixture-author-minimal" titled "Minimal fixture" where
  enacted ("2020-01-01", 20200101)
'''
        proof = r'''private def localModifier : Bool := (show Option Bool from do
  let [s] := modifierExample.sentences | none
  let tree ← (modifierExample.plan s >>= (·.treeAt .enacted2020)).toOption
  let idx := tree.index
  let some entity := idx.named.get? `qualified.entity | none
  let some target := idx.named.get? `qualified.target | none
  let some a := idx.nodes[entity]? | none
  let some b := idx.nodes[target]? | none
  let [modifier] := idx.nodes.toList.filter (·.children.contains entity) | none
  let [adp,member,particle] := modifier.children | none
  let ofNode ← idx.nodes[adp]?
  let xNode ← idx.nodes[particle]?
  let [host] := idx.nodes.toList.filter (·.children.contains target) | none
  let [modifierId,headId] := host.children | none
  let modifierAt ← idx.nodes[modifierId]?
  return member == entity && headId == target && modifierAt.children == modifier.children &&
    modifier.row.grammar.adjunction && !b.row.grammar.adjunction &&
    ofNode.row.shape == .token "of" && xNode.row.shape == .token "x" &&
    (a.row.value.bind List.head?).bind (·.identity) == some ⟨"fixture.a"⟩ &&
    (b.row.value.bind List.head?).bind (·.identity) == some ⟨"fixture.b"⟩).getD false
#guard localModifier
end FixtureCheck
'''
        source = header + article + "\n" + proof
        self.assertEqual(source.count(marker), 1)
        build_fixture_imports(source)
        nested = source.replace(marker, '        | NOUN\n  ' + marker)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Modifier.lean"
            for text, count in [(source, 0), (nested, 1)]:
                path.write_text(text, encoding="utf8")
                report = subprocess.run([sys.executable, "scripts/verification/article_layer_advisory.py",
                                         "--bindings", str(path)], cwd=ROOT, text=True,
                                        capture_output=True, check=True)
                self.assertEqual(report.stdout.count("[ADP] of"), count, report.stdout)
                result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                        capture_output=True, text=True)
                if count:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertTrue(any(msg in result.stdout + result.stderr for msg in
                        ("localModifier", "expected one head")), result.stdout + result.stderr)
                else:
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_legacy_is_exact_and_single_use(self):
        row = dict(path="A.lean", line=12, command="def old := 1")
        legacy = {row["path"]: [fingerprint(row)]}
        self.assertEqual(list(violations([row], legacy)), [])
        for extra in [row, dict(row, path="B.lean"), dict(row, command="def old := 2"),
                      dict(row, command="attribute [legal_model] a")]:
            with self.subTest(extra=extra):
                self.assertEqual(len(list(violations([row, extra], legacy))), 1)

    def test_real_commands_and_embedded_comments(self):
        subprocess.run(["lake", "build", "CnLawNormVerify.ArticleBoundary"], cwd=ROOT, check=True)
        driver = r'''import CnLawNormVerify.ArticleBoundary
#eval show Lean.CoreM Unit from do
  let source := "import CnLaw.Kernel.Syntax.Article\nformalized_article exampleArticle retained_from .first where\n  | S registration source 1 \"1\"\n    | NOUN \"登记\"\n"
  for (name, preText, postText) in [("valid", "", "\n/- def fake := 1 -/"),
      ("model", "private def stray := 1\n", ""),
      ("annotation", "", "\nattribute [legal_model] registration"),
      ("plainType", "", "\ninductive Kind where | token"),
      ("typedAlias", "", "\nabbrev Shape : Type := Nat"),
      ("modelAlias", "", "\nabbrev oldModel := 42"),
      ("markedType", "", "\n@[legal_model] inductive BadType where | one"),
      ("wrapper", "", "\nopen Lean in\ndef stray := 1"),
      ("finiteBudget", "set_option maxHeartbeats 900000 in\n", ""),
      ("nestedBudget", "set_option maxRecDepth 4096 in\nset_option maxHeartbeats 900000 in\n", ""),
      ("unlimitedBudget", "set_option maxHeartbeats 0 in\n", ""),
      ("hiddenDefinition", "", "\nset_option maxHeartbeats 900000 in\ndef stray := 1")] do
    CnLawNormVerify.ArticleBoundary.inspect name (source.replace "formalized_article exampleArticle" (preText ++ "formalized_article exampleArticle") ++ postText)
'''
        result = subprocess.run(["lake", "env", "lean", "--stdin"], input=driver, cwd=ROOT,
                                stdout=subprocess.PIPE, encoding="utf-8", check=True)
        self.assertEqual([json.loads(line)["path"] for line in result.stdout.splitlines()],
                         ["model", "annotation", "modelAlias", "markedType", "wrapper", "unlimitedBudget", "hiddenDefinition"])

    def test_commit_and_ci_reject_handwritten_model_attributes_only_in_articles(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            subprocess.run(["git", "init", "--quiet", folder], check=True)

            def git(*args):
                return subprocess.check_output(
                    ["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.com", *args],
                    cwd=root, encoding="utf-8",
                ).strip()

            def audit(*args):
                stderr = StringIO()
                with patch.object(check_article_style, "ROOT", root), \
                        patch.object(sys, "argv", ["check_article_style.py", *args]), redirect_stderr(stderr):
                    result = check_article_style.main()
                return result, stderr.getvalue()

            chapter = root / CHAPTER
            chapter.mkdir(parents=True)
            legacy = chapter / "Legacy.lean"
            article = chapter / "New.lean"
            legacy.write_text('import CnLaw.Kernel.Syntax.Article\n@[legal_model] def old := true\n', encoding="utf-8")
            git("add", "--", str(legacy))
            self.assertEqual(audit()[0], 0)
            git("commit", "--quiet", "-m", "Fixture legacy source")
            base = git("rev-parse", "HEAD")
            article.write_text(
                'import CnLaw.Kernel.Syntax.Article\n'
                'formalized_article fixture retained_from .first where\n'
                '  | S sample source 1 "1"\n    | NOUN "甲"\n'
                '    | CCONJ "和" => (ClauseTree.word { explanation := "旧包装", value := .fromSyntax })\n'
                '    | CCONJ "或", { explanation := "节点注记", value := .fromSyntax }\n'
                '    | PART "的" through .first => ClauseTree.word { explanation := "分版", value := .fromSyntax }\n'
                '    | NOUN "乙" => use_term earlier.term => ClauseTree.word { explanation := "术语", value := .fromSyntax }\n'
                '    | PRON "unboundPronoun"\n'
                '  | S tuple source 1 "2" ({ value := do let (x, y) := (1, 2); pure x })\n'
                '    | NOUN "X" => model item := (let k := 1; k) => { explanation := "local" }\n'
                '  | S inferred source "3" ({ value := (let x := 1; some x) })\n'
                '    | NOUN "Y"\n'
                '  | S bound source "4" ({ value := do let x ← some 1; pure x })\n'
                '    | NOUN "Z"\n'
                '    | NOUN "F" => model currentField := 1 => { explanation := "root_field" }\n'
                '    | VERB "V" => model r := { applies := id, blocked := fun _ => false } => { explanation := "r" }\n'
                '    | NOUN "N" => model q := CnLaw.Syntax.CompiledCondition.fact => { explanation := "q" }\n'
                '    | NOUN "W" => model v := (let applies := record.applies; applies) => { explanation := "CompiledCondition.fact" }\n'
                '@[simp, legal_model] inductive OldCategory where | example\n'
                'open Lean in\nattribute [local legal_auxiliary "legacy"] OldCategory\n'
                'attribute [-legal_model] OldCategory\n'
                '/- attribute [legal_auxiliary "comment"] OldCategory -/\n'
                '/- CNLAW-EMBEDDED-TESTS\n#guard true\nCNLAW-END-TESTS -/\n',
                encoding="utf-8",
            )
            git("add", "--", str(article))
            stage_status, stage_error = audit()
            git("commit", "--quiet", "-m", "Fixture invalid article")
            ci_status, ci_error = audit("--base", base)
            self.assertEqual((stage_status, ci_status), (1, 1))
            self.assertEqual(stage_error, ci_error)
            self.assertIn("spelling-only: unboundPronoun", stage_error)
            self.assertEqual(stage_error.count("handwritten compiled condition"), 1, stage_error)
            self.assertIn("hand-built model item", stage_error)
            self.assertEqual(stage_error.count("handwritten rule applicability"), 2, stage_error)
            self.assertEqual(stage_error.count("hand-built sentence value"), 3, stage_error)
            self.assertEqual(stage_error.count("handwritten legal_model attribute"), 2, stage_error)
            self.assertEqual(stage_error.count("handwritten legal_auxiliary attribute"), 1, stage_error)
            self.assertEqual(stage_error.count("redundant ClauseTree.word wrapper"), 2, stage_error)
            self.assertIn("keep the edition range and inherit the relation with []", stage_error)

    def test_explicit_case_marker_uses_only_actual_qualifying_phrase(self):
        # Exact parser and strict gate. A typed structural case word is not
        # a free semantic payload, and cannot license bare content or a
        # second/detached/mis-role occurrence. The source spelling is unchanged.
        prefix = ('import CnLaw.Kernel.Syntax.Article\n'
                  'formalized_article grammarCase retained_from .enacted1982 where\n'
                  '  | S sample source 1 "1"\n'
                  '    | NOUN\n')
        legal = ('      | NOUN .adjunction .nmod\n'
                 '        | NOUN "head"\n'
                 '        | PART "marker" .case\n'
                 '      | NOUN "target"\n')
        variants = {
            "valid": (legal, []),
            "wrongRole": (legal.replace('"marker" .case', '"marker" .obj'), ["marker"]),
            "ordinary": (legal.replace('.adjunction .nmod', '.nmod'), ["marker"]),
            "duplicate": (legal.replace('        | PART "marker" .case\n',
                '        | PART "marker" .case\n        | PART "other" .case\n'), ["marker", "other"]),
            # A direct case word after the actual qualifying nominal phrase
            # and before the unique outer head is also valid geometry.
            "directQualifier": (legal.replace('        | PART "marker" .case\n',
                '      | PART "marker" .case\n'), []),
            "detached": (legal.replace('        | PART "marker" .case\n', '')
                .replace('      | NOUN .adjunction .nmod\n',
                         '      | PART "marker" .case\n      | NOUN .adjunction .nmod\n'), ["marker"]),
            "afterHead": (legal.replace('        | PART "marker" .case\n', '') +
                '      | PART "marker" .case\n', ["marker"]),
            "noHead": (legal.replace('        | NOUN "head"\n', ''), ["marker"]),
        }
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            fields = {}
            for label, (text, expected) in variants.items():
                file = root / f"{label}.lean"
                file.write_text(prefix + text, encoding="utf8", newline="\n")
                fields[str(file)] = expected
            manifest = root / "files.txt"
            manifest.write_text("\n".join(fields), encoding="utf8")
            parsed = run_article_layer_parser(manifest, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stdout + parsed.stderr)
            docs = json.loads(parsed.stdout)
            for file, expected in fields.items():
                document = docs[file]
                self.assertFalse(document["parseError"], document)
                issues = check_article_style.findings(document)
                spelling = [row["text"] for row in issues if row["kind"] == "spelling-only"]
                self.assertIn("target", spelling)
                if Path(file).stem != "noHead":
                    self.assertIn("head", spelling)
                self.assertEqual([word for word in spelling if word in {"marker", "other"}], expected, file)

    def test_direct_case_marker_requires_an_actual_qualifier_and_unique_head(self):
        prefix = ('import CnLaw.Kernel.Syntax.Article\n'
                  'formalized_article sample retained_from .enacted1982 where\n'
                  '  | S clause source 1 "1"\n'
                  '    | NOUN\n')
        valid = ('      | ADJ "qualifier" .amod\n'
                 '      | PART "marker" .case\n'
                 '      | NOUN "head"\n')
        variants = {
            "valid": (valid, False),
            "nominal": (valid.replace('ADJ "qualifier" .amod', 'PROPN "qualifier" .nmod'), False),
            "wrongRole": (valid.replace('.amod', '.obj'), True),
            "headBefore": (valid.replace('      | PART "marker" .case\n      | NOUN "head"',
                '      | NOUN "head"\n      | PART "marker" .case'), True),
            "duplicateHead": (valid + '      | NOUN "otherHead"\n', True),
            "noHead": (valid.replace('      | NOUN "head"\n', ''), True),
            "ambiguousCase": (valid.replace('      | PART "marker" .case\n',
                '      | PART "marker" .case\n      | PART "other" .case\n'), True),
            "temporalPostposition": (valid.replace('PART "marker"', 'ADP "marker"'), True),
            "adjectivePhrase": ('      | ADJ .amod\n        | ADJ "qualifier"\n'
                '        | PART "marker" .case\n      | NOUN "head"\n', False),
        }
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = {}
            for label, (body, expected) in variants.items():
                p = root / f"{label}.lean"
                p.write_text(prefix + body, encoding="utf8", newline="\n")
                files[str(p)] = expected
            inputs = root / "files.txt"
            inputs.write_text("\n".join(files), encoding="utf8", newline="\n")
            parsed = run_article_layer_parser(inputs, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stdout + parsed.stderr)
            docs = json.loads(parsed.stdout)
            for file, expected in files.items():
                self.assertFalse(docs[file]["parseError"], docs[file])
                bare = [x["text"] for x in check_article_style.findings(docs[file]) if x["kind"] == "spelling-only"]
                self.assertEqual("marker" in bare, expected, file)
                self.assertIn("qualifier", bare)

    def test_direct_copula_reuses_unique_nominal_geometry(self):
        prefix = ('import CnLaw.Kernel.Syntax.Article\n'
                  'formalized_article grammarCopula retained_from .enacted1982 where\n'
                  '  | S sample source 1 "1"\n')
        simple = ('    | NOUN "subject" .nsubj\n'
                  '    | AUX "copula" .cop\n'
                  '    | NOUN "predicate"\n')
        # CopularLayout shares grammatical structure with selected-tree
        # predication. Subjectless clauses and verbal/adjectival complements
        # are legitimate geometry, not inferred subjects or legal models.
        # NativeNominalPredications.lean independently checks subject.none,
        # the complement kind, the absence of untyped legal modality, and
        # true shared-subject scope. Here each spelling-only occurrence is
        # checked exactly so grammatical coverage cannot hide a bare content
        # word, invent a subject, or accept malformed role geometry.
        rows = {
            "nominal": (simple, ["subject", "predicate"]),
            "wrongRole": (simple.replace('.cop', '.aux'), ["subject", "copula", "predicate"]),
            "wrongPOS": (simple.replace('AUX "copula"', 'VERB "copula"'), ["subject", "copula", "predicate"]),
            "noSubject": (simple.replace('    | NOUN "subject" .nsubj\n', ''), ["predicate"]),
            "twoSubjects": (simple.replace('    | AUX', '    | NOUN "other" .nsubj\n    | AUX'), ["subject", "other", "copula", "predicate"]),
            "twoCopulas": (simple.replace('    | AUX', '    | AUX "other" .cop\n    | AUX'), ["subject", "other", "copula", "predicate"]),
            "twoNominals": (simple + '    | NOUN "other"\n', ["subject", "copula", "predicate", "other"]),
            "verbal": (simple.replace('NOUN "predicate"', 'VERB "predicate"'), ["subject", "predicate"]),
            "adjectival": (simple.replace('NOUN "predicate"', 'ADJ "predicate"'), ["subject", "predicate"]),
            "wrongSubjectRole": (simple.replace('.nsubj', '.obj'), ["subject", "copula", "predicate"]),
            "noComplement": (simple.replace('    | NOUN "predicate"\n', ''), ["subject", "copula"]),
            "conflictingComplementKinds": (simple + '    | ADJ "other"\n', ["subject", "copula", "predicate", "other"]),
            "wrongComplementRole": (simple.replace('NOUN "predicate"', 'NOUN "predicate" .obj'), ["subject", "copula", "predicate"]),
        }
        # Same generic source geometry across languages, including a different
        # linear order. A spelling match alone must not override the role.
        rows.update({
            "English": (simple.replace('"copula"', '"is"'), ["subject", "predicate"]),
            "French": (simple.replace('"copula"', '"est"'), ["subject", "predicate"]),
            "Japanese": (simple.replace('"copula"', '"です"').replace(
                '    | AUX "です" .cop\n    | NOUN "predicate"\n',
                '    | NOUN "predicate"\n    | AUX "です" .cop\n'), ["subject", "predicate"]),
            "FrenchWrongRole": (simple.replace('"copula"', '"est"').replace('.cop', '.aux'), ["subject", "est", "predicate"]),
        })
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = {}
            for label, (body, expected) in rows.items():
                p = root / f"{label}.lean"
                p.write_text(prefix + body, encoding="utf8", newline="\n")
                files[str(p)] = expected
            inputs = root / "files.txt"
            inputs.write_text("\n".join(files), encoding="utf8", newline="\n")
            parsed = run_article_layer_parser(inputs, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stdout + parsed.stderr)
            docs = json.loads(parsed.stdout)
            for file, expected in files.items():
                self.assertFalse(docs[file]["parseError"], docs[file])
                bare = [x["text"] for x in check_article_style.findings(docs[file]) if x["kind"] == "spelling-only"]
                self.assertCountEqual(bare, expected, file)

    def test_direct_relative_marker_requires_actual_nominal_host(self):
        prefix = ('import CnLaw.Kernel.Syntax.Article\n'
                  'formalized_article grammarRelative retained_from .enacted1982 where\n'
                  '  | S sample source 1 "1"\n')
        simple = ('    | NOUN .obj\n'
                  '      | VERB .adjunction .acl\n'
                  '        | PRON "relativeObject" .obj\n'
                  '        | VERB "predicate"\n'
                  '        | PART "marker" .mark\n'
                  '      | NOUN "head"\n')
        variants = {
            "relative": (simple, False),
            "wrongRel": (simple.replace(".acl", ".advcl"), True),
            "wrongRole": (simple.replace(".mark", ".advmod"), True),
            "wrongPOS": (simple.replace('PART "marker"', 'ADP "marker"'), True),
            "wrongHost": (simple.replace("NOUN .obj", "VERB .obj"), True),
            "twoHeads": (simple + '      | NOUN "secondHead"\n', True),
            "twoPredicates": (simple.replace('        | PART', '        | VERB "secondPredicate"\n        | PART'), True),
            "doubleMarker": (simple.replace('        | PART', '        | PART "other" .mark\n        | PART'), True),
            "noPredicate": (simple.replace('        | VERB "predicate"\n', ''), True),
        }
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = {}
            for label, (body, expected) in variants.items():
                p = root / f"{label}.lean"
                p.write_text(prefix + body, encoding="utf8", newline="\n")
                files[str(p)] = expected
            inputs = root / "files.txt"
            inputs.write_text("\n".join(files), encoding="utf8", newline="\n")
            parsed = run_article_layer_parser(inputs, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stdout + parsed.stderr)
            docs = json.loads(parsed.stdout)
            for file, expected in files.items():
                self.assertFalse(docs[file]["parseError"], docs[file])
                bare = [x["text"] for x in check_article_style.findings(docs[file]) if x["kind"] == "spelling-only"]
                self.assertEqual("marker" in bare, expected, file)
                self.assertIn("relativeObject", bare)

    def test_direct_conditional_suffix_requires_actual_matrix(self):
        prefix = ('import CnLaw.Kernel.Syntax.Article\n'
                  'formalized_article grammarConditional retained_from .enacted1982 where\n'
                  '  | S sample source 1 "1"\n')
        simple = ('    | VERB\n'
                  '      | S .conditional\n'
                  '        | VERB condition trigger\n'
                  '          | VERB "antecedent" => model trigger : ObjectId := ⟨"fixture.trigger"⟩\n'
                  '        | PART "marker" .mark\n'
                  '      | VERB "matrix"\n')
        variants = {
            "conditional": (simple, "marker", False),
            "Japanese": (simple.replace('"marker"', '"なら"'), "なら", False),
            "wrongRole": (simple.replace(".mark", ".advmod"), "marker", True),
            "wrongPOS": (simple.replace('PART "marker"', 'ADP "marker"'), "marker", True),
            "wrongClause": (simple.replace(".conditional", ".purpose"), "marker", True),
            "noInput": (simple.replace(" condition trigger", ""), "marker", True),
            "wrongHost": (simple.replace("    | VERB\n", "    | NOUN\n", 1), "marker", True),
            "noMatrix": (simple.replace('      | VERB "matrix"\n', ''), "marker", True),
            "secondMatrix": (simple + '      | VERB "second"\n', "marker", True),
            "doubleMarker": (simple.replace('        | PART', '        | PART "other" .mark\n        | PART'), "marker", True),
            "notFinal": (simple.replace('        | PART "marker" .mark\n',
                '        | PART "marker" .mark\n        | VERB "another"\n'), "marker", True),
        }
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = {}
            for label, (body, marker, expected) in variants.items():
                p = root / f"{label}.lean"
                p.write_text(prefix + body, encoding="utf8", newline="\n")
                files[str(p)] = (marker, expected)
            inputs = root / "files.txt"
            inputs.write_text("\n".join(files), encoding="utf8", newline="\n")
            parsed = run_article_layer_parser(inputs, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stdout + parsed.stderr)
            docs = json.loads(parsed.stdout)
            for file, (marker, expected) in files.items():
                self.assertFalse(docs[file]["parseError"], docs[file])
                bare = [x["text"] for x in check_article_style.findings(docs[file]) if x["kind"] == "spelling-only"]
                self.assertEqual(marker in bare, expected, file)
                if file.endswith("conditional.lean"):
                    self.assertIn("matrix", bare)

    def test_phrase_model_accepts_applied_type_like_leaf(self):
        prefix = ('import CnLaw.Kernel.Syntax.Article\n'
                  'namespace NativeModelType\n'
                  'formalized_article typedArticle retained_from .enacted1982 where\n'
                  '  | S sample source 1 "1"\n')
        suffix = '\nend NativeModelType\n'
        phrase = ('    | NOUN model minimum : NumericComparison true true := .ge\n'
                  '      | NOUN "quantity"\n')
        leaf = '    | NOUN "quantity" => model minimum : NumericComparison true true := .ge\n'
        rows = {
            "phrase": (phrase, False),
            "leaf": (leaf, False),
            "parenthesized": (phrase.replace('NumericComparison true true', '(NumericComparison true true)'), False),
            "untyped": (phrase.replace(' : NumericComparison true true', ''), False),
            "nextModel": (phrase.replace(' := .ge', ' := .ge model second : Nat := 1'), False),
            "malformed": (phrase.replace(' := .ge', ' .ge'), True),
            "unclosed": (phrase.replace('NumericComparison true true', '(NumericComparison true true'), True),
        }
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = {}
            for label, (body, _) in rows.items():
                p = root / f"{label}.lean"
                p.write_text(prefix + body + suffix, encoding="utf8", newline="\n")
                files[label] = str(p)
            inputs = root / "files.txt"
            inputs.write_text("\n".join(files.values()), encoding="utf8", newline="\n")
            parsed = run_article_layer_parser(inputs, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stdout + parsed.stderr)
            docs = json.loads(parsed.stdout)
            for label, (_, error) in rows.items():
                doc = docs[files[label]]
                self.assertEqual(doc["parseError"], error, doc)
                if not error:
                    models = [m for m in doc["modelInventory"] if m["model"] == "minimum"]
                    self.assertEqual(len(models), 1)
                    self.assertFalse(models[0]["gateCandidate"])
            phrase_key = next(m["key"] for m in docs[files["phrase"]]["modelInventory"] if m["model"] == "minimum")
            leaf_key = next(m["key"] for m in docs[files["leaf"]]["modelInventory"] if m["model"] == "minimum")
            # The declaration role differs, but both annotation AST and value agree.
            self.assertEqual(leaf_key[1][0], "null")
            self.assertEqual(leaf_key[1][1][0], ":")
            self.assertEqual(phrase_key[1], leaf_key[1][1][1])
            self.assertEqual(phrase_key[2], leaf_key[2])
            next_models = [m["model"] for m in docs[files["nextModel"]]["modelInventory"]]
            self.assertIn("second", next_models)

    def test_native_coordinator_uses_actual_shared_runtime_layout(self):
        prefix = ('import CnLaw.Kernel.Syntax.Article\n'
                  'formalized_article grammarCoord retained_from .enacted1982 where\n'
                  '  | S sample source 1 "1"\n'
                  '    | VERB\n')
        simple = ('      | VERB "first"\n      | CCONJ "and"\n'
                  '      | VERB "second" .conj\n')
        rows = {
            "simple": (simple, False),
            "comma": (simple.replace('      | CCONJ', '      | PUNCT ","\n      | CCONJ'), False),
            "wrongRole": (simple.replace('.conj', '.obj'), True),
            "unmarked": (simple.replace(' .conj', ''), True),
            "sharedSuffix": (simple + '      | NOUN "object" .obj\n', True),
            "detached": ('      | CCONJ "and"\n      | VERB "first"\n      | VERB "second" .conj\n', True),
        }
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            files = {}
            for label, (body, expected) in rows.items():
                p = root / f"{label}.lean"
                p.write_text(prefix + body, encoding="utf8", newline="\n")
                files[str(p)] = expected
            inputs = root / "files.txt"
            inputs.write_text("\n".join(files), encoding="utf8", newline="\n")
            parsed = run_article_layer_parser(inputs, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stdout + parsed.stderr)
            docs = json.loads(parsed.stdout)
            for file, expected in files.items():
                self.assertFalse(docs[file]["parseError"], docs[file])
                bare = [x["text"] for x in check_article_style.findings(docs[file]) if x["kind"] == "spelling-only"]
                self.assertEqual("and" in bare, expected, file)
                self.assertIn("first", bare)

    def test_model_advisories_are_separate_from_style_failures(self):
        with tempfile.TemporaryDirectory() as folder:
            directory = Path(folder)
            article = directory / "Example.lean"
            article.write_text(
                'import CnLaw.Kernel.Syntax.Article\n'
                'formalized_article auditExample retained_from .first where\n'
                '  | S auditSentence source 1 "1" model scopeQuery : (Nat → Nat → Nat → Nat) :=\n'
                '      (fun a b c => let total := a + b; total + c)\n'
                '    | VERB model branchQuery := (match true with | true => 1 | false => 0)\n'
                '      | VERB "X" => model action := (let x := 1; x) => { explanation := "Value." }\n'
                '      | NOUN "P" => model witness : (1 = 1) := (by let h : (1 = 1) := rfl; exact h) => { explanation := "Proof." }\n',
                encoding="utf-8",
            )
            manifest = directory / "manifest.txt"
            manifest.write_text(str(article), encoding="utf-8")
            parsed = run_article_layer_parser(manifest, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stderr)
            document = json.loads(parsed.stdout)[str(article)]
            self.assertFalse(document["parseError"])
            self.assertEqual(document["style"], [])
            rows = {r["model"]: r for r in document["modelAdvisories"]}
            self.assertEqual(set(rows), {"scopeQuery", "branchQuery", "action"})
            self.assertEqual(rows["scopeQuery"]["functionArrows"], 3)
            self.assertTrue(rows["scopeQuery"]["localBindings"])
            self.assertTrue(rows["branchQuery"]["caseAnalysis"])
            self.assertTrue(rows["action"]["localBindings"])
            self.assertEqual(len(list(check_article_style.new_manual_models({}, document))), 3)
            self.assertEqual(list(check_article_style.new_manual_models(document, document)), [])
            formatted = article.read_text(encoding="utf-8").replace("let x := 1; x", "let x  :=  1; x")
            article.write_text(formatted, encoding="utf-8")
            parsed = run_article_layer_parser(manifest, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stderr)
            changed = json.loads(parsed.stdout)[str(article)]
            self.assertEqual(list(check_article_style.new_manual_models(document, changed)), [])

            article.write_text(formatted.replace("S auditSentence ", "S differentSentence "), encoding="utf-8")
            parsed = run_article_layer_parser(manifest, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stderr)
            moved = json.loads(parsed.stdout)[str(article)]
            self.assertFalse(moved["parseError"])
            self.assertTrue(all(row["owner"] == "auditExample.differentSentence"
                                for row in moved["modelAdvisories"]))
            self.assertEqual(len(list(check_article_style.new_manual_models(document, moved))), 3)


    def test_native_closed_data_keeps_inventory_without_manual_assembly_advisory(self):
        with tempfile.TemporaryDirectory() as folder:
            directory = Path(folder)
            article = directory / "Example.lean"
            article.write_text(
                'import CnLaw.Kernel.Syntax.Article\n'
                'open CnLaw CnLaw.Objects CnLaw.LegalModel\n'
                'formalized_article auditExample retained_from .first where\n'
                '  | S auditSentence source 1 "1"\n'
                '    | NOUN "system" => model system : ObjectId := ⟨"classification.actual"⟩\n'
                '    | NOUN "category" => model declaredCategory : ObjectRef := (.category system ⟨"category.actual"⟩)\n'
                '    | NOUN "category" => model literalCategory : CnLaw.Objects.ObjectRef := (.category ⟨"classification.actual"⟩ ⟨"category.literal"⟩)\n'
                '    | NOUN "right" => model rightPosition : CnLaw.LegalModel.NamedNormativePosition := { identity := ⟨"right.actual"⟩, kind := .right }\n'
                '    | NOUN "selector" => model selectedCategory : ObjectRef := (.category system declaredCategory)\n'
                '    | NOUN "computed" => model computedCategory : ObjectRef := (.category system ⟨"category." ++ "computed"⟩)\n'
                '    | NOUN "wrong type" => model wrongTypeCategory : Nat := (.category system ⟨"category.actual"⟩)\n'
                '    | NOUN "conditional" => model conditionalModel := (if true then declaredCategory else literalCategory)\n',
                encoding="utf-8",
            )
            manifest = directory / "manifest.txt"
            manifest.write_text(str(article), encoding="utf-8")
            parsed = run_article_layer_parser(manifest, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stderr)
            document = json.loads(parsed.stdout)[str(article)]
            self.assertFalse(document["parseError"])
            rows = {r["model"]: r for r in document["modelInventory"]}
            self.assertEqual(rows["declaredCategory"]["nativeData"], "sourceBoundDeclaration")
            for name in ("literalCategory", "rightPosition"):
                self.assertEqual(rows[name]["nativeData"], "closedLiteral")
            for name in ("declaredCategory", "literalCategory", "rightPosition"):
                self.assertFalse(rows[name]["candidate"])
                self.assertFalse(rows[name]["gateCandidate"])
            self.assertTrue(rows["declaredCategory"]["application"])
            self.assertTrue(rows["rightPosition"]["record"])
            self.assertEqual({r["model"] for r in document["modelAdvisories"]},
                             {"selectedCategory", "computedCategory", "wrongTypeCategory", "conditionalModel"})
            self.assertTrue(rows["conditionalModel"]["gateCandidate"])
            self.assertNotIn("nativeData", rows["computedCategory"])

    def test_inventory_covers_explicit_composition_and_distinguishes_tree_operations(self):
        with tempfile.TemporaryDirectory() as folder:
            directory = Path(folder)
            article = directory / "Example.lean"
            article.write_text(
                'import CnLaw.Kernel.Syntax.Article\n'
                'formalized_article auditExample retained_from .first where\n'
                '  | S auditSentence source 1 "1"\n'
                '    ({ conclusion := "Explicit value.", scopeNote := "", value := some (first, second) })\n'
                '    | NOUN model derived := PropertyAttribution.mk\n'
                '      | NOUN "A" => model first : ObjectId := ⟨"first"⟩ => { explanation := "Value." }\n'
                '      | NOUN "B" .nmod => model second : ObjectId := ⟨"second"⟩ => { explanation := "Value." }\n'
                '    | NOUN model pair := (first, auditSentence.second)\n'
                '      | NOUN "C"\n'
                '    | NOUN model collection : (List ObjectId) := [first, second]\n'
                '      | NOUN "D"\n'
                '    | NOUN model selection : (Bool → ObjectId) := (fun b => if b then first else second)\n'
                '      | NOUN "E"\n'
                '    | NOUN model independent : (Nat → Nat) := (fun n => n + 1)\n'
                '      | NOUN "F"\n'
                '    | NOUN model hidden := (sharedHelper first auditSentence.second)\n'
                '      | NOUN "G"\n',
                encoding="utf-8",
            )
            manifest = directory / "manifest.txt"
            manifest.write_text(str(article), encoding="utf-8")
            parsed = run_article_layer_parser(manifest, os.environ, include_style=True)
            self.assertEqual(parsed.returncode, 0, parsed.stderr)
            document = json.loads(parsed.stdout)[str(article)]
            self.assertFalse(document["parseError"])
            rows = {r["model"]: r for r in document["modelInventory"]}
            self.assertEqual(set(rows), {"derived", "first", "second", "pair",
                "collection", "selection", "independent", "hidden", "value"})
            self.assertTrue(rows["derived"]["derivedConstructor"])
            self.assertFalse(rows["derived"]["candidate"])
            self.assertFalse(rows["first"]["candidate"])
            self.assertTrue(rows["collection"]["collection"])
            self.assertTrue(rows["selection"]["caseAnalysis"])
            self.assertTrue(rows["independent"]["candidate"])
            self.assertFalse(rows["independent"]["gateCandidate"])
            for name in ("pair", "collection", "selection", "hidden", "value"):
                self.assertTrue(rows[name]["gateCandidate"])
                self.assertEqual(set(rows[name]["sourceReferences"]), {"first", "second"})
            self.assertEqual({r["model"] for r in check_article_style.new_manual_models({}, document)},
                             {"pair", "collection", "selection", "hidden", "value"})
            self.assertEqual(list(check_article_style.new_manual_models(document, document)), [])

    def test_embedded_retention_uses_actual_base_and_handles_renames(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            old = root / "CnLaw/Semantics/ExampleLaw/Old.lean"
            old.parent.mkdir(parents=True)
            original = "def source := 1\n" + ("/- CNLAW-EMBEDDED-TESTS\n#guard true\nCNLAW-END-TESTS -/\n")
            old.write_text(original, encoding="utf-8")
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.test",
                            "commit", "-qm", "base"], cwd=root, check=True)
            with patch.object(check_article_style, "ROOT", root):
                old.write_text("def source := 1\n", encoding="utf-8")
                subprocess.run(["git", "add", "."], cwd=root, check=True)
                self.assertIn("existing embedded regression block disappeared",
                              check_article_style.embedded_retention_errors(None, "HEAD")[0])
                old.write_text(original, encoding="utf-8")
                new = old.with_name("Renamed.lean")
                old.rename(new)
                subprocess.run(["git", "add", "-A"], cwd=root, check=True)
                self.assertEqual(check_article_style.embedded_retention_errors(None, "HEAD"), [])
                new.write_text(original.replace("CNLAW-END-TESTS -/", ""), encoding="utf-8")
                subprocess.run(["git", "add", "-A"], cwd=root, check=True)
                self.assertTrue(check_article_style.embedded_retention_errors(None, "HEAD"))

    def test_author_source_accepts_coordinates_only(self):
        subprocess.run(["lake", "build", "CnLaw.Kernel.Syntax.Article"], cwd=ROOT, check=True)
        for source in ["(default : Nat)", '.first 7 "1"']:
            with self.subTest(source=source):
                driver = (
                    "import CnLaw.Kernel.Syntax.Article\n"
                    "formalized_article sample retained_from .first where\n"
                    f"  | S phrase source {source}\n"
                    '    | NOUN "甲"\n'
                )
                result = subprocess.run(["lake", "env", "lean", "--stdin"], input=driver, cwd=ROOT,
                                        encoding="utf-8", capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("expected articleSourceNumber or articleSourceParagraph", result.stdout)

    def test_adjacent_query_cannot_hide_in_an_unmarked_file(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            paths = []
            example = root / CHAPTER / "001-Fixture.lean"
            example.parent.mkdir(parents=True)
            example.write_text("import CnLaw.Kernel.Syntax.Article\nformalized_article demo where\n", encoding="utf8")
            for directory in (CHAPTER, "CnLaw/Semantics/Shared/"):
                for name, body in [("002-Query", "def querySocial := publicManagement.managementInputsFor"),
                                   ("Imports", "-- no commands")]:
                    path = directory + name + ".lean"
                    paths.append(path)
                    (root / path).parent.mkdir(exist_ok=True, parents=True)
                    (root / path).write_text("import Init\nnamespace Fixture\n" + body + "\nend Fixture\n")
            rows = outside_commands(paths, root)
            self.assertEqual([(r["path"], r["line"]) for r in rows],
                             [(CHAPTER + "002-Query.lean", 3)])

    def test_production_requires_indented_subtrees(self):
        driver = r'''import CnLaw.Kernel.Syntax.Article
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for source in ["| ([hidden])", "| ((| NOUN\n        | ADJ \"平等\"))", "| (hidden)"] do
    if (Parser.runParserCategory env `articleIndentedLine source).isOk then
      throwError "removed opaque author node still parses: {source}"
  unless (Parser.runParserCategory env `articleIndentedLine "| NOUN \"平等\"").isOk do
    throwError "native word node must still parse"
'''
        subprocess.run(["lake", "env", "lean", "--stdin"], input=driver,
                       cwd=ROOT, encoding="utf-8", check=True)

    def test_only_unified_node_model_parses(self):
        driver = r'''import CnLaw.Kernel.Syntax.Article
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let binding := " sample : Nat := 1 => { explanation := \"fixture\" }"
  unless (Parser.runParserCategory env `term ("model" ++ binding)).isOk do
    throwError "unified model failed to parse"
  if (Parser.runParserCategory env `term ("model root_field" ++ binding)).isOk then
    throwError "removed model output annotation still parses"
  if (Parser.runParserCategory env `term
      "use_term other.term as root_field sample => sample").isOk then
    throwError "removed term output annotation still parses"
  let phrase := fun keyword => Parser.runParserCategory env `articlePhraseExport (keyword ++ " parts := (a, b)")
  unless (phrase "model").isOk do
    throwError "phrase-local model failed to parse"
  if (phrase "bind_selected").isOk then
    throwError "obsolete phrase keyword still parses"
  if (Parser.runParserCategory env `term
      "node_version retained_from .amended2004 => hidden").isOk then
    throwError "removed edition branch syntax still parses"
  for name in ["model_word", "model_phrase"] do
    if (Parser.runParserCategory env `term (name ++ binding)).isOk then
      throwError "removed model keyword still parses: {name}"
'''
        subprocess.run(["lake", "env", "lean", "--stdin"], input=driver,
                       cwd=ROOT, encoding="utf-8", check=True)

    def test_reject_manual_word_and_relation_anchors(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            path = CHAPTER + "ManualSlots.lean"
            (root / path).parent.mkdir(parents=True)
            (root / path).write_text(
                "import CnLaw.Kernel.Syntax.Article\nset_option maxHeartbeats 900000 in\nformalized_article demo retained_from .amended2004 where\n"
                '  | S sample source 2 "1"\n    | NOUN\n'
                '      | ADP "以" [] at_slot intro\n'
                '      | VERB "为" [relation] at_slot link , { explanation := "test" }\n'
                '      | NOUN "基础" => model basis : Nat := 1 at_slot ⟨`basis, .nominal⟩ => exampleNode\n'
                '      | NOUN "at_slot" -- at_slot inside comments is inert\n', encoding="utf-8", newline="\r\n")
            rows = outside_commands([path], root)
            self.assertEqual([row["line"] for row in rows], [6, 7, 8])
            errors = list(violations(rows, {}))
            self.assertEqual(len(errors), 3)
            self.assertTrue(all("owning phrase" in msg for msg in errors))
            self.assertTrue(all("[]" in msg for msg in errors[:2]))
            self.assertIn("inline source", errors[2])
            self.assertIn("extend kernel inference", errors[2])

    def test_collected_term_reuses_only_matching_members(self):
        header = (ROOT / "tests/fixtures/authoring/editions/RetainedWindows.lean").read_text(
            encoding="utf-8").split("namespace IndexShadow", 1)[0]
        build_fixture_imports(header)
        # A lexical reference retains its own occurrence and resolves actual
        # members from the selected source. Never generate a copied list.
        body = r'''formalized_article demo retained_from .amended2004 where
  | S origin source 1 "1"
    | NOUN retained_from .amended2004 export_term exampleTerm
      | NOUN "甲" => model firstPart : ObjectId := ⟨"a"⟩ => { explanation := "甲" }
      | CCONJ "和"
      | NOUN "乙" .conj => model secondPart : ObjectId := ⟨"b"⟩ => { explanation := "乙" }
    | PUNCT "。"
  | S reused source 1 "2"
    | NOUN "甲和乙" retained_from .amended2004 => use_term origin.exampleTerm as cited => { explanation := "复用" }
    | PUNCT "。"
private def collectionChecks (e : Edition) : Bool := (show Option Bool from do
  let db ← fixture demo fun owner edition => do
    guard (twoEditions.contains edition)
    if owner == `origin then return (1,"1","甲和乙。")
    if owner == `reused then return (1,"2","甲和乙。")
    none
  let s ← (db.atEdition (demo.key `reused) e).toOption
  let hit ← (query s `reused.cited).toOption
  let link ← (hit.cursor.resolve `origin.exampleTerm).toOption
  let group ← link.origin.projectedGroup
  let ids ← group.members.mapM (·.identity)
  -- A lexical reference has its own source occurrence, not copied members.
  return link.targetKey == demo.key `origin && link.target.edition == e &&
    link.origin.spelling == "甲和乙" && hit.cursor.spelling == "甲和乙" &&
    link.origin.node.row.grammar.category == .lex .NOUN &&
    hit.cursor.node.row.grammar.category == .lex .NOUN &&
    hit.cursor.node.children.isEmpty && ids == [⟨"a"⟩,⟨"b"⟩]).getD false
#guard twoEditions.all collectionChecks
'''
        variants = [
            ("Correct", body, True),
            ("WrongEdition", body.replace('retained_from .amended2004 => use_term', 'retained_from .amended2018 => use_term'), False),
            ("WrongCategory", body.replace('NOUN "甲和乙"', 'VERB "甲和乙"'), False),
            ("Shorter", body.replace('NOUN "甲和乙"', 'NOUN "甲"'), False),
            ("Duplicated", body.replace('NOUN "甲和乙"', 'NOUN "甲甲乙"'), False),
            ("Swapped", body.replace('NOUN "甲和乙"', 'NOUN "乙和甲"'), False),
            ("Missing", body.replace('origin.exampleTerm as cited', 'origin.missing as cited'), False),
            ("Description", body.replace('{ explanation := "复用" }', '{ description := "此处的用法" }'), True),
        ]
        # A lexical modifier belongs to its exact nominal head, not a tuple.
        adjective = body.replace('NOUN "甲" =>', 'ADJ "甲" .amod =>').replace(
            '      | CCONJ "和"\n', '').replace('NOUN "乙" .conj =>', 'NOUN "乙" =>').replace(
            '甲和乙', '甲乙').replace(
            '  let group ← link.origin.projectedGroup\n  let ids ← group.members.mapM (·.identity)',
            '  let head ← (link.origin.nominalHead).toOption\n'
            '  let [qualifier] ← (link.origin.nominalDependents (· == .amod)).toOption | none\n'
            '  guard (head.node.row.grammar.category == .lex .NOUN && head.spelling == "乙" && qualifier.spelling == "甲")\n'
            '  let ids ← [qualifier, head].mapM (·.identity)')
        variants.extend([("NominalModifier", adjective, True),
                         ("WrongHead", adjective.replace('NOUN "乙" =>', 'VERB "乙" =>'), False)])
        # One shared import/domain; the negative semantic cases explicitly
        # prove their guards false rather than recompiling every module.
        combined = header + "\n".join("namespace " + name + "\n" +
            (code if expected else code.replace("#guard twoEditions.all collectionChecks",
                                               "#guard !(twoEditions.all collectionChecks)")) +
            "\nend " + name for name, code, expected in variants) + "\n"
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                                input=combined, capture_output=True, encoding="utf-8")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        # Only the forged author declaration is expected to fail, not a
        # downstream use of the unavailable `demo`. Pin the actual offending
        # key position rather than accepting any compiler error in this file.
        override = header + body.split("private def collectionChecks", 1)[0].replace(
            '{ explanation := "复用" }', '{ model := "替换" }')
        wire = override.encode("utf-8")
        field_byte = wire.index('{ model := "替换" }'.encode("utf-8")) + 2
        command_line = override[:override.index("formalized_article demo")].count("\n") + 1
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                                input=wire, capture_output=True)
        report = (result.stdout + result.stderr).decode("utf-8")
        self.assertNotEqual(result.returncode, 0)
        errors = [line for line in report.splitlines() if ": error:" in line]
        self.assertEqual(errors, [f"<stdin>:{command_line}:0: error: at byte (some {field_byte}): "
                                  "unsupported semantic annotation"], report)

    def test_first_conjunct_enters_and_leaves_the_export(self):
        # Use the formal-tree address and the compiled payload reader. A word still
        # printed outside a closed window must not inherit its expired binding.
        source = (ROOT / "tests/fixtures/authoring/editions/RetainedWindows.lean").read_text(encoding="utf-8")
        header = source.split("namespace IndexShadow", 1)[0]
        build_fixture_imports(header, "CnLawNormVerify.Discovery")
        fixture = source.split("namespace IndexShadow\n", 1)[1].split("end IndexShadow", 1)[0]
        reverse = fixture.split('    | NOUN "团结"', 1)[0] + r'''    | NOUN as qualities
      | NOUN "团结" =>
          model unity : CnLaw.Objects.ObjectId := ⟨"unity"⟩ =>
            { explanation := "共同首项。", value := .term unity }
      | PUNCT "、" through .amended2004
      | NOUN "互助" .conj through .amended2004 =>
          model aid : CnLaw.Objects.ObjectId := ⟨"aid"⟩ =>
            { explanation := "仅旧版参与本组。", value := .term aid }
    | NOUN "互助" retained_from .amended2018
    | ADJ retained_from .amended2018
      | ADJ "和谐" =>
          model harmony : ObjectId := ⟨"harmony"⟩ =>
            { explanation := "单独绑定新版原词。", value := .term harmony }
    | NOUN "关系"
    | PUNCT "。"
private def reverseChecks : Option Bool := do
  let db ← fixture archived fun owner e => do
    guard (twoEditions.contains e)
    if owner == `anchorClause then return (4,"1","列明事项。")
    else if owner == `varied then
      return (4,"1",if e == .amended2018 then "例示平等团结互助和谐关系。" else "例示平等、团结、互助关系。")
    else none
  for e in twoEditions do
    let s ← (db.atEdition (archived.key `varied) e).toOption
    let q ← (query s `varied.qualities).toOption
    let members := q.cursor.coordination.map (·.members) <|> q.cursor.children
    let ids ← (← members).mapM Cursor.identity
    guard (ids == (if e == .amended2018 then [⟨"unity"⟩] else [⟨"unity"⟩,⟨"aid"⟩]) &&
      (query s `varied.aid).toOption.isSome == (e == .amended2004))
  return true
#guard reverseChecks == some true
'''
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "WindowExport.lean"
            path.write_text(header + "namespace Entering\n" + fixture + "\nend Entering\n"
                            + "namespace Leaving\n" + reverse + "\nend Leaving\n", encoding="utf-8")
            subprocess.run(["lake", "env", "lean", f"--root={folder}", "-o",
                            str(path.with_suffix(".olean")), str(path)], cwd=ROOT, check=True)
            env = os.environ.copy()
            env["LEAN_PATH"] = os.pathsep.join(filter(None, [folder, env.get("LEAN_PATH")]))
            result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, env=env,
                                    input='import WindowExport\nimport CnLawNormVerify.Discovery\n'
                                          '#eval show Lean.MetaM Unit from discoverNormVerifyFor ["WindowExport"]\n',
                                    stdout=subprocess.PIPE, encoding="utf-8", check=True)
        rows = [json.loads(line) for line in result.stdout.splitlines() if line.startswith("{")]
        selected = [(r["sentence"], r["edition"], [text for text, bound in r["mappedText"][0]["pieces"] if bound])
                    for r in rows if r["kind"] == "realized_positions" and r["sentence"].endswith(".varied")]
        self.assertCountEqual(selected, [
            ("Entering.varied", "2004-03-14", ["互助"]),
            ("Entering.varied", "2018-03-11", ["互助", "和谐"]),
            ("Leaving.varied", "2004-03-14", ["团结", "互助"]),
            ("Leaving.varied", "2018-03-11", ["团结", "和谐"]),
        ])

    def test_phrase_windows_against_independent_printings(self):
        src = (ROOT / "tests/fixtures/authoring/editions/RetainedWindows.lean").read_text(encoding="utf-8")
        body = src.split("namespace ReorderedModifiers\n", 1)[1].split("end ReorderedModifiers", 1)[0]
        header = src.split("namespace IndexShadow", 1)[0]
        build_fixture_imports(header)
        first = "retained_from .amended2004 through .amended2004"
        second = "retained_from .amended2018"
        cases = {
            "Correct": body,
            "ShortEnd": body.replace(first, "through .amended2004"),
            "Coexist": body.replace('      | NOUN "关系"', '      | NOUN through .amended2018\n        | NOUN "关系"'),
            "Overlap": body.replace(first, "retained_from .amended2004"),
            "Gap": body.replace("reordered retained_from .amended2004",
                                       "reordered retained_from .amended2003"),
            "WrongEdition": body.replace(first, "LATER").replace(second, first).replace("LATER", second),
            "BadAttachment": body.replace(".adjunction " + second, ".projection " + second),
        }
        # All declarations compile. Only the fixture assertion should reject
        # a wrong window or tree, at the exact line for that mutation.
        driver, expected = header, []
        for name, text in cases.items():
            driver += f"\nnamespace {name}\n"
            if name not in ("Correct", "ShortEnd", "Coexist"):
                expected.append(driver.count("\n") + text.split("#guard", 1)[0].count("\n") + 1)
            driver += text + f"\nend {name}\n"
        result = subprocess.run(["lake", "env", "lean", "--stdin"], input=driver, cwd=ROOT,
                                encoding="utf-8", capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        messages = [line for line in result.stdout.splitlines() if ": error" in line]
        self.assertEqual([int(line.split(":")[1]) for line in messages], expected, result.stdout)
        self.assertEqual(result.stdout.count("did not evaluate to `true`"), len(expected),
                         result.stdout)


class ArticleLayerPartitionTests(unittest.TestCase):
    def test_native_light_and_legacy_partition_is_exact(self):
        from verification.article_layer_advisory import _merge_layer_partition, _layer_partition
        light = {"static.lean": [{"article": "a"}]}
        old = {"legacy.lean": {"parseError": True, "diagnostics": ["exact old error"]}}
        paths = ["static.lean", "legacy.lean"]
        self.assertEqual(_merge_layer_partition(paths, light, ["legacy.lean"], old),
                         {**light, **old})
        for fallback in ([], ["unknown.lean"], ["legacy.lean", "legacy.lean"],
                         ["static.lean", "legacy.lean"]):
            with self.assertRaises(ValueError):
                _layer_partition(paths, light, fallback)
        for legacy in ({}, {**old, "unknown.lean": []}, {"static.lean": []}):
            with self.assertRaises(ValueError):
                _merge_layer_partition(paths, light, ["legacy.lean"], legacy)

    def test_duplicate_parser_json_fails_closed(self):
        from verification.article_layer_advisory import _strict_json
        with self.assertRaises(ValueError):
            _strict_json('{"a.lean": [], "a.lean": []}')
