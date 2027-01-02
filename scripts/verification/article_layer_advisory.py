"""Compute display-only original-text labels; source comments are optional legacy output."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unicodedata

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from sync_registry import is_semantics_test
from semantic_mutation_check import mask_lean_source

TAG = "-- AI 层级原文："


CONTENT_ROLES = {"NOUN", "PROPN", "PRON", "VERB", "ADJ", "NUM"}
STRUCTURAL_ROLES = {"ADP", "ADV", "AUX", "CCONJ", "SCONJ", "DET", "PART"}


def generated_layer_comment_spans(text: str) -> list[tuple[int, int]]:
    """Locate only real generated line comments, never strings or block comments."""
    comments: list[int] = []
    mask_lean_source(text, referent_docs={}, line_comments=comments)
    spans = []
    for start in comments:
        if not text.startswith(TAG, start):
            continue
        line_start = text.rfind("\n", 0, start) + 1
        end = text.find("\n", start)
        if end == -1:
            end = len(text)
        if not text[line_start:start].strip():
            # The entire line is only a generated comment.
            spans.append((line_start, min(end + 1, len(text))))
        else:
            # Preserve the code and its original line ending.
            while start > line_start and text[start - 1] in " \t":
                start -= 1
            if end > start and text[end - 1] == "\r":
                end -= 1
            spans.append((start, end))
    return spans


def strip_generated_layer_comments(text: str) -> str:
    for start, end in reversed(generated_layer_comment_spans(text)):
        text = text[:start] + text[end:]
    return text


def render_layer(line: str, label: str) -> str:
    """Attach a generated label to its own header, never to the next child."""
    code = line.rstrip("\r\n")
    prefix, marker, _ = code.partition(TAG)
    # Only replace a trailing generated comment, not a token in quoted text.
    if marker and '--' not in prefix and not re.sub(r'"(?:[^"\\]|\\.)*"', '', prefix).count('"'):
        code = prefix.rstrip()
    inline = f"{code}  {label}"
    width = sum(2 if unicodedata.east_asian_width(c) in "WF" else 1
                for c in inline.expandtabs(8))
    if width <= 120 and "--" not in code:
        return inline + "\n"
    indent = re.match(r"[ \t]*", code).group()
    return f"{code}\n{indent}  {label}\n"


def _strict_json(text):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"Duplicate parser key: {key}")
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=unique)


def _layer_partition(paths, light, fallback):
    """The actual native recognizer must account for every requested path."""
    if (not isinstance(light, dict) or not isinstance(fallback, list)
            or any(not isinstance(path, str) for path in fallback)
            or len(set(paths)) != len(paths) or len(set(fallback)) != len(fallback)
            or set(light) & set(fallback)
            or set(light) | set(fallback) != set(paths)):
        raise ValueError("Incomplete or conflicting article parser partition")
    return fallback


def _merge_layer_partition(paths, light, fallback, legacy):
    _layer_partition(paths, light, fallback)
    if not isinstance(legacy, dict) or set(legacy) != set(fallback):
        raise ValueError("Incomplete or conflicting legacy parser rows")
    return {path: light[path] if path in light else legacy[path] for path in paths}


def run_article_layer_parser(manifest: Path, env, *, include_style=False):
    # No duplicate parser logic, no file-name eligibility policy. The actual
    # Lean recognizer determines the light subset. Every other source is
    # parsed using the original import environment, including exact errors.
    paths = [row.removesuffix("\r") for row in manifest.read_text(encoding="utf-8").split("\n")
             if row.removesuffix("\r")]
    parser_env = {**env, "CNLAW_ARTICLE_LAYER_INPUT": str(manifest),
                  "CNLAW_ARTICLE_STYLE": "1" if include_style else "0"}
    parser_env.pop("CNLAW_ARTICLE_LAYER_LEGACY_REPORT", None)
    with tempfile.TemporaryDirectory(prefix="article-layer-", dir=manifest.parent) as folder:
        work = Path(folder)
        driver = work / "ArticleLayerDriver.lean"
        report = work / "legacy.json"
        driver.write_text("import CnLawNormVerify.ArticleLayersStatic\n#articleLayersStatic\n", encoding="utf-8")
        compiled = subprocess.run(
            ["lake", "build", "CnLawNormVerify.ArticleLayersStatic"],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", env=env,
        )
        if compiled.returncode:
            return compiled
        light = subprocess.run(
            ["lake", "env", "lean", str(driver)],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
            env={**parser_env, "CNLAW_ARTICLE_LAYER_LEGACY_REPORT": str(report),
                 "CNLAW_ARTICLE_LAYER_ROOT": str(ROOT.resolve())},
        )
        if light.returncode:
            return light
        rows = _strict_json(light.stdout)
        fallback = _layer_partition(paths, rows, _strict_json(report.read_text(encoding="utf-8")))
        if not fallback:
            return light
        legacy_manifest = work / "legacy-files.txt"
        legacy_manifest.write_text("\n".join(fallback), encoding="utf-8")
        # Retain the exact original parser import order; ArticleLayers adds
        # just the common AST reader, not the static recognizer's extra imports.
        driver.write_text(
            "import CnLaw.Kernel.Syntax.Compiler.Grammar\n"
            "import CnLaw.Kernel.Syntax.Compiler.Closed\n"
            "import CnLaw.Kernel.Syntax.Reference.Interpretations\n"
            "import CnLaw.Kernel.Syntax.Source.EditionRegistry\n"
            "import CnLawNormVerify.ArticleLayers\n#articleLayers\n", encoding="utf-8")
        prepared = subprocess.run(
            ["lake", "build", "CnLaw.Kernel.Syntax.Reference.Interpretations"],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", env=env,
        )
        if prepared.returncode:
            return prepared
        legacy = subprocess.run(
            ["lake", "env", "lean", str(driver)],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
            env={**parser_env, "CNLAW_ARTICLE_LAYER_INPUT": str(legacy_manifest)},
        )
        if legacy.returncode:
            return legacy
        merged = _merge_layer_partition(paths, rows, fallback, _strict_json(legacy.stdout))
        return subprocess.CompletedProcess(light.args, 0, json.dumps(merged, ensure_ascii=False),
                                           light.stderr + legacy.stderr)


def report_coverage_inventory(data: dict, *, strict: bool = False) -> None:
    """Inventory all authored articles without claiming semantic completeness."""
    count = unresolved = affected = inherited = 0
    for file, commands in data.items():
        source = Path(file)
        label = source.relative_to(ROOT) if source.is_relative_to(ROOT) else source
        for command in commands:
            count += 1
            rows = command["bareLeaves"]
            content = sum(row["role"] in CONTENT_ROLES for row in rows)
            structural = sum(row["role"] in STRUCTURAL_ROLES for row in rows)
            inherit = sum(row["role"] in CONTENT_ROLES and
                          row.get("reason") == "unverified-inheritance" for row in rows)
            inherited += inherit
            unresolved += content
            affected += bool(content)
            print(f'{label}:{command["start"]}: {command["article"]}: '
                  f'待核绑定 {content} 处（其中 {inherit} 处待验证继承），待核结构作用 {structural} 处')
    if not count:
        raise SystemExit("No formalized_article declarations found; cannot inventory coverage.")
    print(f"{count} formalized_article declarations inventoried. "
          "No article is certified by this structural inventory.")
    if strict and unresolved:
        raise SystemExit(
            f"Semantic coverage blocked: {affected}/{count} articles have {unresolved} "
            f"material source nodes awaiting a binding or verified inherited model; "
            f"{inherited} explicitly request inheritance. "
            "Run --bindings for source locations. These findings are unresolved, "
            "not a claim that every node needs a separate model.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="*", help="default: all tracked Lean sources")
    parser.add_argument("--fix", action="store_true", help="opt in to refreshing legacy generated comments")
    parser.add_argument("--preview-labels", action="store_true",
                        help="display generated source labels without writing them to source")
    parser.add_argument("--syntax-audit", action="store_true",
                        help="inventory actual author parser forms in formal sources and fixtures separately")
    parser.add_argument("--model-audit", action="store_true",
                        help="report source-local model candidates for structural derivation review")
    parser.add_argument("--all-models", action="store_true",
                        help="list every authored model and explicit sentence value, including non-candidates")
    parser.add_argument("--bindings", action="store_true",
                        help="list nodes with spelling/POS but no direct formal binding")
    parser.add_argument("--reject-unbound-content", action="store_true",
                        help="fail on unresolved content-word findings after review")
    parser.add_argument("--coverage-inventory", action="store_true",
                        help="inventory every formalized article without claiming it passed")
    parser.add_argument("--require-coverage", action="store_true",
                        help="fail the repository structural gate on unreviewed material nodes")
    args = parser.parse_args()
    args.coverage_inventory = args.coverage_inventory or args.require_coverage
    args.model_audit = args.model_audit or args.all_models
    if args.preview_labels and (args.fix or args.syntax_audit or args.model_audit or args.bindings or
                                args.reject_unbound_content or args.coverage_inventory):
        parser.error("--preview-labels is an independent read-only display")
    if args.syntax_audit and (args.model_audit or args.fix or args.bindings or
                              args.reject_unbound_content or args.coverage_inventory):
        parser.error("--syntax-audit is a separate non-blocking inventory")
    if args.model_audit and (args.fix or args.bindings or args.reject_unbound_content or args.coverage_inventory):
        parser.error("--model-audit is a separate non-blocking inventory")
    if args.require_coverage and args.paths:
        parser.error("required repository coverage cannot be restricted to selected paths")
    if args.fix and (args.bindings or args.reject_unbound_content or args.coverage_inventory):
        parser.error("binding audits never edit source")
    if args.coverage_inventory and (args.bindings or args.reject_unbound_content):
        parser.error("choose the inventory or the detailed binding audit")
    pathspec = (["CnLaw/Semantics/**/*.lean", "tests/fixtures/authoring/**/*.lean"] if args.syntax_audit else
                ["CnLaw/**/*.lean"] if args.coverage_inventory or args.model_audit else ["*.lean"])
    paths = args.paths
    if not paths:
        listed = subprocess.check_output(
            ["git", "ls-files", "-z", "-co", "--exclude-standard", "--", *pathspec], cwd=ROOT)
        paths = sorted(path for p in set(listed.split(b"\0"))
                       if p and (path := ROOT / os.fsdecode(p)).is_file()
                       and (args.syntax_audit or not is_semantics_test(path, ROOT)))

    candidates = {}
    for path in paths:
        lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
        if any("formalized_article" in line for line in lines):
            candidates[str(path.resolve())] = lines
    if not candidates:
        if args.coverage_inventory:
            raise SystemExit("No formalized_article source files found.")
        print("Reviewed 0 formalized_article commands (non-blocking).")
        return
    with tempfile.TemporaryDirectory() as directory:
        manifest = Path(directory) / "files.txt"
        manifest.write_text("\n".join(candidates), encoding="utf-8")
        parsed = run_article_layer_parser(manifest, os.environ, include_style=args.model_audit or args.syntax_audit)
        if parsed.returncode:
            raise SystemExit(parsed.stdout + parsed.stderr)
        data = parsed.stdout
    # A malformed file is an explicit error object even in display-only mode.
    # Validate the complete manifest before any labels are written or counted.
    for file, document in json.loads(data).items():
        if isinstance(document, dict) and document.get("parseError"):
            details = "".join(document.get("diagnostics", []))
            raise SystemExit(f"{file}: could not parse the article\n{details}")
    if args.syntax_audit:
        formal, fixtures = Counter(), Counter()
        for file, document in json.loads(data).items():
            if document["parseError"]:
                raise SystemExit(f"{file}: could not parse the article for the syntax audit")
            source = Path(file)
            label = source.relative_to(ROOT) if source.is_relative_to(ROOT) else source
            target = fixtures if ("tests" in label.parts or is_semantics_test(source, ROOT)) else formal
            for row in document["syntaxUsage"]:
                target[row["kind"]] += 1
                print(f'{label}:{row["line"]}: {row["kind"]}')
        print("Actual parsed syntax kinds (formal | test):")
        for kind in sorted(formal.keys() | fixtures.keys()):
            print(f"{kind}: {formal[kind]} | {fixtures[kind]}")
        print("Observed forms only; generated syntax and independent capabilities require separate review.")
        return
    if args.model_audit:
        inventory = json.loads(data)
        total = candidates_count = gate_count = inferred = 0
        for file, document in inventory.items():
            if document["parseError"]:
                raise SystemExit(f"{file}: could not parse the article for the model audit")
            source = Path(file)
            label = source.relative_to(ROOT) if source.is_relative_to(ROOT) else source
            rows = document["modelInventory"]
            total += len(rows)
            candidates_count += sum(row["candidate"] for row in rows)
            gate_count += sum(row["gateCandidate"] for row in rows)
            inferred += sum(row["derivedConstructor"] for row in rows)
            for row in rows if args.all_models else document["modelAdvisories"]:
                details = []
                if row["localBindings"]:
                    details.append("局部绑定")
                if row["caseAnalysis"]:
                    details.append("分支计算")
                if row["functionArrows"] >= 3:
                    details.append(f'{row["functionArrows"]} 个函数箭头')
                if row["lambda"]:
                    details.append("匿名函数")
                if row["collection"]:
                    details.append("显式元组或列表")
                if row["record"]:
                    details.append("复合构造")
                if row["application"]:
                    details.append("显式函数应用")
                if row["sourceReferences"]:
                    details.append("句内名称：" + "、".join(row["sourceReferences"]))
                if row["derivedConstructor"]:
                    details.append("短语隐式应用")
                if not details:
                    details.append("显式值或引用")
                disposition = ("新增修改门禁候选" if row["gateCandidate"] else
                               "审计候选" if row["candidate"] else "普通声明")
                print(f'{label}:{row["line"]}: {row["model"]}：{disposition}；{"、".join(details)}。')
        print(f"Model inventory: {total} source declarations, {inferred} inferred phrase operations, "
              f"{candidates_count} review candidates ({gate_count} added/changed gate candidates). "
              "Candidates are not proof of structural redundancy.")
        return
    if args.coverage_inventory:
        report_coverage_inventory(json.loads(data), strict=args.require_coverage)
        return
    if args.bindings or args.reject_unbound_content:
        bare_content = bare_structure = 0
        for file, commands in json.loads(data).items():
            source = Path(file)
            label = source.relative_to(ROOT) if source.is_relative_to(ROOT) else source
            for command in commands:
                for row in command["bareLeaves"]:
                    role = row["role"]
                    if role in CONTENT_ROLES:
                        bare_content += 1
                        detail = ("实质词叶：已请求从句法推导，尚未经模型核验"
                                  if row.get("reason") == "unverified-inheritance" else
                                  "实质词叶：无直接模型绑定，核对是否由短语承载")
                    elif role in STRUCTURAL_ROLES:
                        bare_structure += 1
                        detail = "结构词叶：核对作用域及所属关系"
                    else:
                        continue
                    owner = (f' ｜ 上层 {row["ownerLine"]}：{row["ownerText"]}'
                             if row.get("ownerText") else "")
                    windows = "".join(
                        f' ｜ 沿革 {window["from"]}' +
                        (f' 至 {window["through"]}' if window["through"] else " 起")
                        for window in row.get("versionWindows", []))
                    print(f'{label}:{row["line"]}: {detail} [{role}] {row["quotation"]}{owner}{windows}')
        print(f"Direct bindings not found: {bare_content} content and {bare_structure} structural leaves. "
              "Review phrase coverage and rule consumption separately.")
        if args.reject_unbound_content and bare_content:
            raise SystemExit(1)
        return
    articles = labels = 0
    for file, commands in json.loads(data).items():
        source = Path(file)
        label = source.relative_to(ROOT) if source.is_relative_to(ROOT) else source
        lines = candidates[file]
        existing, wanted = set(), {}
        for command in commands:
            articles += 1
            existing.update(i for i in range(command["start"] - 1, command["end"])
                            if lines[i].lstrip().startswith(TAG))
            for row in command["layers"]:
                i = row["line"] - 1
                quote = row["quotation"]
                if not quote or i in wanted:
                    print(f"ADVISORY {label}:{i + 1}: 无法生成唯一、非空的层级原文标注")
                    continue
                wanted[i] = f'{TAG}{row["role"]}｜{quote}'
        labels += len(wanted)
        if args.preview_labels:
            for i, rendered_label in sorted(wanted.items()):
                print(f"{label}:{i + 1}: {rendered_label[len(TAG):]}")
        if not args.fix:
            # Absence of a generated display comment is not an authoring issue.
            continue
        consumed = set()
        output = []
        for i, line in enumerate(lines):
            if i in wanted:
                rendered = render_layer(line, wanted[i])
                parts = rendered.splitlines(keepends=True)
                if lines[i:i + len(parts)] != parts:
                    print(f"ADVISORY {label}:{i + 1}: "
                          f"原文标注缺失或过时：{wanted[i][len(TAG):]}")
                elif len(parts) == 2:
                    consumed.add(i + 1)
                output.append(rendered)
            elif i not in existing:
                output.append(line)
        for i in sorted(existing - consumed):
            print(f"ADVISORY {label}:{i + 1}: 孤立的层级原文标注：只标句子和短语，词叶不需此注释")
        if wanted:
            source.write_text("".join(output), encoding="utf-8")
    print(f"Reviewed {labels} sentence and phrase labels in {articles} "
          "formalized_article commands (non-blocking).")


if __name__ == "__main__":
    main()
