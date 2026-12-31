#!/usr/bin/env python3
"""Opt-in verification of a trusted checkout. Never a replacement for verify.py."""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import hashlib
import unicodedata
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

from lean_module_path import module_name_for_path, source_path_for_module
from semantic_mutation_check import mask_lean_source
from sync_registry import is_semantics_test
from verification.check_architecture_imports import ARTICLE, LEGACY, module_roles

ROOT = Path(__file__).resolve().parents[1]
LAW = Path("CnLaw/Semantics/Constitution")
NAME = r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*"
IMPORTS = ["CnLaw.Kernel.Syntax.Article", "CnLaw.Semantics.Constitution.Editions"]
CAP = 64 * 1024 * 1024


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def signature(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


@dataclass(frozen=True)
class Owner:
    file: str
    module: str
    namespace: str
    name: str
    opens: tuple[str, ...]
    formal: bool
    sha: str

    @property
    def qualified(self):
        return self.namespace + "." + self.name


def catalog(root):
    """Discover ownership only. The Lean header reader checks the actual syntax."""
    owners = []
    paths, names = set(), set()
    for file in sorted((root / LAW).rglob("*.lean"), key=lambda p: p.as_posix()):
        if is_semantics_test(file, root):
            continue
        rel = file.relative_to(root)
        require(file.resolve() == root / rel, f"noncanonical path {rel}")
        text = file.read_text("utf8")
        if not module_roles(rel, text)[0]:
            continue
        require(unicodedata.normalize("NFC", rel.as_posix()) == rel.as_posix(), rel)
        mod = module_name_for_path(rel)
        require(source_path_for_module(mod).as_posix() == rel.as_posix() and rel.as_posix().casefold() not in paths, rel)
        paths.add(rel.as_posix().casefold())
        masked = mask_lean_source(text)
        commands = list(ARTICLE.finditer(masked))
        require(len(commands) == 1, f"expected one author declaration in {rel}")
        header = masked[:commands[0].start()]
        match = re.match(r"\s*formalized_article\s+([A-Za-z_][A-Za-z0-9_]*)\s", masked[commands[0].start():])
        scopes = re.findall(rf"(?m)^[ \t]*namespace[ \t]+({NAME})[ \t]*$", header)
        imports = re.findall(r"(?m)^[ \t]*import[ \t]+(\S+)", header)
        require(imports == IMPORTS and match and len(scopes) == 1, f"unsupported header {rel}")
        opened = tuple(n for line in re.findall(r"(?m)^[ \t]*open[ \t]+(.+)$", header) for n in line.split())
        require(all(re.fullmatch(NAME, n) and n not in {"hiding", "renaming", "scoped", "in"}
                    for n in opened), f"non-simple open {rel}")
        # Only previously reviewed, explicitly typed Readings may require
        # a compiled projection. No fallback on a parser or lowering error.
        formal = bool(LEGACY.search(header))
        if formal:
            defs = re.findall(rf"(?m)^[ \t]*def\s+({NAME})\s*:\s*CnLaw\.Syntax\.Static\.Readings\s*:=", header)
            require(len(defs) == len(LEGACY.findall(header)) and defs, f"unapproved declaration {rel}")
        owner = Owner(rel.as_posix(), mod, scopes[0], match[1], opened, formal, digest(file))
        require(owner.qualified not in names, f"duplicate symbol {owner.qualified}")
        names.add(owner.qualified)
        owners.append(owner)
    require(owners, "empty author inventory")
    return owners


def generate(owners):
    """These files select actual declarations. Never generate article contents."""
    # Only allow identifiers from the validated path/name grammar in generated Lean.
    worker = ["import CnLawTools.Constitution"]
    reference = ["import CnLaw.Kernel.Syntax.Artifact.Codec", "import CnLaw.Kernel.Syntax.Tree.Audit", "import CnLaw.Generated.Corpus.Constitution", "import CnLaw.Kernel.Syntax.Compiler.StaticRoster"]
    items = []
    for row in owners:
        reference.append("import " + row.module)
        opened = ",".join("`" + n for n in row.opens)
        entry = f'input "{row.file}" `{row.namespace} `{row.name} [{opened}]'
        if row.formal:
            worker.append("import " + row.module)
            entry += f' (some (include_str "sealed/{row.file}", ArticleData.ofArticle {row.qualified}))'
        items.append(entry)
    worker.extend(["open CnLawTools.Constitution CnLaw.Syntax.Static.Artifact",
                   "unsafe def main := start #[\n  " + ",\n  ".join(items) + "]"])
    modules = ",\n    ".join("`" + row.module for row in owners)
    reference.extend(["open CnLaw CnLaw.Syntax.Static CnLaw.Syntax.Static.Artifact",
                      "open CnLaw.Semantics.Constitution",
                      'elab "acceptedArticles%" : term => do',
                      "  let modules : List Lean.Name := [\n    " + modules + "]",
                      "  let articleType := Lean.mkApp3 (Lean.mkConst ``Article) (Lean.mkConst ``Edition)",
                      "    (Lean.mkConst ``Label) (Lean.mkConst ``Bindings)",
                      "  Lower.StaticRoster.expression articleType (some modules)",
                      "def main (args : List String) : IO Unit := do",
                      '  let [path] := args | throw <| IO.userError "missing output path"',
                      "  let articles : List (Article Edition Label Bindings) := acceptedArticles%",
                      "  let .ok packet := Packet.fromArticles articlePreparedWindows.family.instrument articleOrdinals",
                      '    articlePreparedWindows.referenceFor? articles | throw <| IO.userError "formal domain"',
                      '  let .ok _ := Corpus.auditRegistered CnLaw.Generated.Corpus.Constitution.archive',
                      '    articlePreparedWindows.referenceFor? articles | throw <| IO.userError "formal source audit"',
                      "  let wire := Artifact.encode packet",
                      '  let .ok _ := Artifact.verify (64*1024*1024) packet wire | throw <| IO.userError "formal wire"',
                      "  IO.FS.writeFile path wire"])
    return tuple("\n".join(lines) + "\n" for lines in (worker, reference))


def sources(root):
    # Author data, tests, actual history generator, toolchain and all legal dependencies.
    files = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "corpus/manifest.json", "CnLaw/Generated/Corpus/Constitution.lean",
             "scripts/verify_static_batch.py", "scripts/verification/check_architecture_imports.py",
             "scripts/verification/generate_constitution_historical_corpus.py",
             "scripts/lean_module_path.py", "scripts/sync_registry.py", "scripts/semantic_mutation_check.py"]
    for directory, pattern in (("CnLaw/Kernel", "*.lean"), ("CnLawTools", "*.lean"), ("CnLawNormVerify", "*.lean"),
                               (LAW, "*.lean"), ("corpus/constitution-history", "*")):
        files.extend(p.relative_to(root).as_posix() for p in (root / directory).rglob(pattern)
                     if p.is_file() and "__pycache__" not in p.parts)
    return {p: digest(root / p) for p in sorted(files)}


def snapshot(root, owners, commands):
    files = sources(root)
    for row in owners:
        require(files.get(row.file) == row.sha, f"stale:{row.file}")
    return signature(dict(files=files, owners=[asdict(o) for o in owners],
                          commands=commands, schema=2))


def write_inputs(root, stage, owners, commands):
    for name, text in zip(("Read.lean", "Formal.lean"), commands, strict=True):
        (stage / name).write_bytes(text.encode("utf8"))
    for owner in owners:
        path = stage / "sealed" / owner.file
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / owner.file, path)
        require(digest(path) == owner.sha, f"stale staging source {owner.file}")


def checked_bytes(path):
    require(path.is_file() and not path.is_symlink() and 0 < path.stat().st_size <= CAP, path)
    with path.open("rb") as f:
        data = f.read(CAP+1)
    require(0 < len(data) <= CAP, path)
    return data


def compare(stage, phases):
    expected = checked_bytes(stage / "formal.bin")
    for i in range(phases):
        require(checked_bytes(stage / f"{i}.bin") == expected, f"formal packet differs at phase {i}")
    return hashlib.sha256(expected).hexdigest()


def publish(stage, store, policy, wire, count, archive=None):
    # The final directory either contains both files or does not exist.
    # No retries trust arbitrary existing bytes, even if their names match.
    tmp = stage / "publish"
    tmp.mkdir()
    os.replace(stage / "0.bin", tmp / "law.bin")
    require(digest(tmp / "law.bin") == wire, "staged bytes changed")
    receipt = dict(schema=2, source=policy, artifact=wire, owners=count)
    if archive is not None:
        receipt["archive"] = archive
    (tmp / "receipt.json").write_text(json.dumps(receipt, sort_keys=True), "utf8")
    target = store / policy
    if target.exists():
        require(target.is_dir() and not target.is_symlink(), "invalid result directory")
        require(json.loads((target / "receipt.json").read_text("utf8")) == receipt, "stale receipt")
        require(checked_bytes(target / "law.bin") == checked_bytes(tmp / "law.bin"), "stale artifact")
    else:
        os.rename(tmp, target)
    return target


def run_lean(args, stdin="", **kwargs):
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    start = time.monotonic()
    result = subprocess.run(args, cwd=ROOT, env=env, text=True, input=stdin,
                            encoding="utf8", check=True, **kwargs)
    print(f"{args[-1]}: {time.monotonic() - start:.3f}s", flush=True)
    return result


def archive_signature(root):
    # Bind the existing independently generated corpus and edition reference
    # source. The current archive must be identical to the protected baseline.
    paths = ["corpus/manifest.json", "CnLaw/Generated/Corpus/Constitution.lean",
             (LAW / "Editions.lean").as_posix()]
    paths.extend(p.relative_to(root).as_posix() for p in (root / "corpus/constitution-history").rglob("*")
                 if p.is_file() and "__pycache__" not in p.parts)
    relevant = {p: digest(root / p) for p in sorted(paths)}
    return signature(relevant)


def baseline_bytes(directory, trusted_receipt, archive):
    """Only a protected caller may supply the expected receipt SHA, never an author."""
    require(re.fullmatch(r"[0-9a-f]{64}", trusted_receipt), "invalid trusted receipt SHA")
    require(directory.is_dir() and not directory.is_symlink(), "invalid baseline directory")
    raw = checked_bytes(directory / "receipt.json")
    require(hashlib.sha256(raw).hexdigest() == trusted_receipt, "untrusted baseline receipt")
    receipt = json.loads(raw)
    require(receipt.get("schema") == 2 and isinstance(receipt.get("owners"), int) and
            receipt["owners"] > 0 and re.fullmatch(r"[0-9a-f]{64}", receipt.get("source", "")),
            "invalid baseline receipt")
    wire = checked_bytes(directory / "law.bin")
    require(hashlib.sha256(wire).hexdigest() == receipt.get("artifact"), "untrusted baseline packet")
    if receipt.get("archive") != archive:
        return None
    return wire


GEOMETRY_DRIVER = """import CnLawTools.Constitution
import CnLawNormVerify.GeometryPublication
open CnLaw CnLaw.Syntax.Static CnLaw.Syntax.Static.Artifact CnLaw.Semantics.Constitution
def main (args : List String) : IO Unit := do
  let [oldPath,newPath] := args | throw <| IO.userError "expected pinned packets"
  let oldWire ← Artifact.readBounded (64*1024*1024) oldPath
  let newWire ← Artifact.readBounded (64*1024*1024) newPath
  let .ok old := Artifact.decode (64*1024*1024) oldWire | throw <| IO.userError "baseline wire"
  let .ok new := Artifact.decode (64*1024*1024) newWire | throw <| IO.userError "candidate wire"
  let report ← match CnLawNormVerify.GeometryPublication.compare
      CnLaw.Generated.Corpus.Constitution.archive articlePreparedWindows.referenceFor?
      articleOrdinals articlePreparedWindows.family.instrument old new with
    | .ok report => pure report
    | .error error => throw <| IO.userError error
  IO.println s!"geometry compared={report.compared} unknown={report.unknown} structural_pairs={report.structuralPairs}"
  for (ref,site,f) in report.violations do
    IO.println s!"geometry regression: {ref.instrument}/{ref.key}/{site.position.article.key}/{site.position.path}: {f.first}-{f.stop} hides {f.priorFirst}-{f.priorStop}"
  unless report.violations.isEmpty do throw <| IO.userError "source geometry regression"
"""


def geometry_gate(stage, baseline, trusted_receipt, archive):
    if baseline is None:
        print("geometry=unknown (no protected baseline supplied)", flush=True)
        return
    wire = baseline_bytes(baseline, trusted_receipt, archive)
    if wire is None:
        print("geometry=unknown (baseline independent archive differs or was not pinned)", flush=True)
        return
    (stage / "baseline.bin").write_bytes(wire)
    (stage / "Geometry.lean").write_text(GEOMETRY_DRIVER, "utf8")
    run_lean(["lake", "build", "CnLawNormVerify.GeometryPublication"])
    run_lean(["lake", "env", "lean", "-j1", "--run", str(stage / "Geometry.lean"),
              str(stage / "baseline.bin"), str(stage / "formal.bin")])


def verify(root, owners, commands, policy, store, exercise, baseline=None, trusted_receipt=None):
    # This command is opt-in for trusted build trees only. The static reader never
    # receives arbitrary author code or replacement imports from runtime requests.
    run_lean([sys.executable, "scripts/verification/generate_constitution_historical_corpus.py"])
    run_lean(["lake", "build", "CnLawTools.Constitution", *[o.module for o in owners if o.formal]])
    with tempfile.TemporaryDirectory(dir=store, prefix=".stage-") as directory:
        stage = Path(directory)
        write_inputs(root, stage, owners, commands)
        pre = ["lake", "env", "lean", "-j1", "--run"]
        run_lean([*pre, str(stage / "Read.lean"), str(stage), *(["--watch"] if exercise else [])],
                 "refresh\nrebuild\nquit\n" if exercise else "")
        require(snapshot(root, owners, commands) == policy, "source drift before formal comparison")
        run_lean(["lake", "build", *[o.module for o in owners]])
        run_lean([*pre, str(stage / "Formal.lean"), str(stage / "formal.bin")])
        wire = compare(stage, 3 if exercise else 1)
        now = catalog(root)
        require(snapshot(root, now, generate(now)) == policy, "sources changed; restart")
        for row in owners:
            require(digest(stage / "sealed" / row.file) == row.sha, "modified private source")
        archive = archive_signature(root)
        geometry_gate(stage, baseline, trusted_receipt, archive)
        now = catalog(root)
        require(snapshot(root, now, generate(now)) == policy, "source drift during geometry gate")
        require(compare(stage, 3 if exercise else 1) == wire, "packet drift during geometry gate")
        return publish(stage, store, policy, wire, len(owners), archive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="trusted checkout only, compile and compare")
    parser.add_argument("--exercise", action="store_true", help="also verify no-op refresh and forced rebuild")
    parser.add_argument("--approve", help="require a specific previously inspected source signature")
    parser.add_argument("--baseline", type=Path, help="protected verified static-batch result directory")
    parser.add_argument("--baseline-receipt-sha", help="protected baseline receipt digest (not author input)")
    args = parser.parse_args()
    require((args.baseline is None) == (args.baseline_receipt_sha is None), "baseline and trusted SHA must be supplied together")
    owners = catalog(ROOT)
    commands = generate(owners)
    policy = snapshot(ROOT, owners, commands)
    print(json.dumps(dict(owners=len(owners), formal=sum(o.formal for o in owners), source=policy)))
    if args.approve:
        require(args.approve == policy, "source not approved")
    if args.verify:
        require(args.approve == policy, "inspect and approve the trusted source signature first")
        store = ROOT / ".lake" / "static-batch"
        store.mkdir(parents=True, exist_ok=True)
        print(verify(ROOT, owners, commands, policy, store, args.exercise, args.baseline, args.baseline_receipt_sha))


if __name__ == "__main__":
    main()
