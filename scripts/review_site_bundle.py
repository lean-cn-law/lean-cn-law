"""Produce/consume a current law-review input from the approved native packet.

The producer runs only inside an explicitly approved verification checkout.
Pages consumes the resulting data artifact, never executes its contents.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from export_selected_review import checked_edition, revision, select_packet
from verify_static_batch import ROOT, archive_signature, catalog, generate, require, snapshot

NAME = "law-review-current"
WORKBENCH = "workbench.json"
MANIFEST = "manifest.json"
SCHEMA = 1


def read_object(path: Path) -> dict:
    require(path.is_file() and not path.is_symlink(), f"invalid input file: {path}")
    data = json.loads(path.read_text("utf8"))
    require(isinstance(data, dict), "expected JSON object")
    return data


def sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def current_instrument(root: Path) -> str:
    # This packet reader is the original dedicated historical-provider adapter.
    # Obtain its instrument from the canonical source registration, not a
    # central switch or a hardcoded law ID.
    from build_law_review import history_registration
    from normverify_scaffold import load_registered_snapshots
    return history_registration(root, load_registered_snapshots(root))["law"]


def current_edition(root: Path) -> str:
    # The same independently registered historical archive as the site reader.
    sys.path.insert(0, str(root / "corpus/constitution-history"))
    from archive_addresses import body_source_evidence
    rows = body_source_evidence()
    require(rows, "no independently registered source editions")
    return max(row["edition"] for row in rows)


def source_identity(root: Path):
    head = revision(root)
    owners = catalog(root)
    return head, snapshot(root, owners, generate(owners)), archive_signature(root)


def validate_workbench(path: Path, head: str, source: str, artifact: str, edition: str, law: str) -> int:
    data = read_object(path)
    require(data.get("sourceRef") == head and data.get("staticSelection") == {
        "source": source, "artifact": artifact,
    }, "workbench is not the approved source/packet")
    rows = [row for group in data.get("groups", []) for row in group.get("syntaxRows", [])]
    checked = checked_edition("\n".join(json.dumps(row, ensure_ascii=False) for row in rows), edition)
    require(all(row["source"].get("law") == law for row in checked), "wrong packet instrument")
    return len(checked)


def validate_bundle(root: Path, bundle: Path):
    require(bundle.is_dir() and not bundle.is_symlink(), "invalid review input bundle")
    require({p.name for p in bundle.iterdir()} == {MANIFEST, WORKBENCH}, "unexpected review input files")
    head, source, archive = source_identity(root)
    m = read_object(bundle / MANIFEST)
    require(set(m) == {"schema", "commit", "source", "archive", "artifact", "edition", "law", "rows", "workbench"},
            "unexpected review manifest fields")
    require(m["schema"] == SCHEMA and m["commit"] == head and
            m["source"] == source and m["archive"] == archive, "review manifest is stale")
    artifact = m["artifact"]
    require(isinstance(artifact, str) and re.fullmatch(r"[0-9a-f]{64}", artifact), "invalid packet digest")
    require(m["law"] == current_instrument(root) and m["edition"] == current_edition(root), "review artifact does not contain the registered current edition")
    path = bundle / WORKBENCH
    require(read_object(path) and sha(path) == m["workbench"], "review input digest mismatch")
    count = validate_workbench(path, head, source, artifact, m["edition"], m["law"])
    require(type(m["rows"]) is int and count == m["rows"], "review input row count mismatch")
    return (path,)


def produce(root: Path, output: Path, approved_source: str, terminology: Path, approved_artifact=None):
    head, source, archive = source_identity(root)
    require(source == approved_source, "current source not approved")
    packet = root / ".lake/static-batch" / source
    if approved_artifact is None:
        # Preserve the actual existing original gate; its approval digest is
        # supplied by the maintainer, never generated/accepted by this command.
        subprocess.run([sys.executable, "scripts/verify_static_batch.py", "--verify",
                        "--approve", approved_source], cwd=root, check=True)
    receipt = read_object(packet / "receipt.json")
    artifact = receipt["artifact"] if approved_artifact is None else approved_artifact
    edition = current_edition(root)
    law = current_instrument(root)
    # Existing selection verifies the approved source/packet/archive and exact
    # compiled terminology before constructing a single registered edition.
    data = select_packet(packet, approved_source, artifact, edition, None,
                         read_object(terminology), "zh", root)
    require(not output.exists(), "review artifact destination already exists")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".law-review-current-", dir=output.parent) as tmp:
        stage = Path(tmp) / "bundle"
        stage.mkdir()
        path = stage / WORKBENCH
        path.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n", "utf8")
        rows = validate_workbench(path, head, source, artifact, edition, law)
        manifest = dict(schema=SCHEMA, commit=head, source=source, archive=archive,
                        artifact=artifact, edition=edition, law=law, rows=rows, workbench=sha(path))
        (stage / MANIFEST).write_text(json.dumps(manifest, sort_keys=True) + "\n", "utf8")
        # Validate the independently recognized sentence quotation/digest for
        # every exported row before publishing to the Pages input artifact.
        from build_law_review import build
        build(root, Path(tmp) / "check", validate_bundle(root, stage))
        stage.rename(output)
    print(json.dumps(manifest, sort_keys=True))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--approved-source", required=True)
    p.add_argument("--terminology", type=Path, required=True)
    p.add_argument("--approved-artifact", help="Optional externally approved existing packet digest; otherwise run the original verification gate")
    a = p.parse_args()
    produce(ROOT, a.output, a.approved_source, a.terminology, a.approved_artifact)


if __name__ == "__main__":
    main()
