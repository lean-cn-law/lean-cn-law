#!/usr/bin/env python3
"""Read one source of an approved Constitution packet into the existing review workbench."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from project_review_node_interpretations import project
from review_source_explanations import LANGUAGES
from verify_static_batch import ROOT, CAP, archive_signature, catalog, generate, snapshot, require


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checked_packet(directory, source, artifact, current, archive):
    """Trusted verification approvals must also bind the current independent archive."""
    require(re.fullmatch(r"[0-9a-f]{64}", source) and re.fullmatch(r"[0-9a-f]{64}", artifact), "invalid approved digests")
    require(source == current, "stale source approval")
    require(re.fullmatch(r"[0-9a-f]{64}", archive), "invalid current archive digest")
    receipt, packet = directory / "receipt.json", directory / "law.bin"
    require(directory.is_dir() and not directory.is_symlink() and receipt.is_file() and not receipt.is_symlink() and packet.is_file() and not packet.is_symlink(), "invalid packet directory")
    require(receipt.stat().st_size <= 4096, "invalid receipt size")
    row = json.loads(receipt.read_text("utf-8"))
    require(isinstance(row, dict), "invalid receipt")
    owners = row.get("owners")
    require(type(owners) is int and owners > 0 and row == dict(
        schema=2, source=source, artifact=artifact, owners=owners, archive=archive), "receipt mismatch")
    with packet.open("rb") as stream:
        data = stream.read(CAP + 1)
    require(0 < len(data) <= CAP and sha(data) == artifact, "packet digest mismatch")
    return data, owners


def checked_value(row, edition, provision):
    """Check one decoded producer row, without changing its evidence."""
    src = row.get("source", {})
    require(src.get("edition") == edition and src.get("identity") == provision and src.get("registration") == "registered", "selected source mismatch")
    require(row.get("grammarReview", {}).get("schema") == 2, "missing selected review geometry")
    if "competitionReview" in row:
        from review_competition import project_competition
        # Validate even if the selected command is used without the website.
        # Workbench carries the unchanged raw bundle; the site independently
        # verifies the anchor context against the official source.
        import copy
        project_competition(copy.deepcopy(row))
    return row


def checked_row(stdout, edition, provision):
    # A single complete JSON object, not a guessed text/edition or multiple rows.
    return checked_value(json.loads(stdout), edition, provision)


def checked_values(values, edition):
    """Only native registered rows, in one edition, with unique logical identities."""
    rows = []
    seen = set()
    locations = set()
    for row in values:
        source = row.get("source", {})
        identity = source.get("identity")
        require(isinstance(identity, str) and identity and identity not in seen,
                "missing or repeated selected identity")
        row = checked_value(row, edition, identity)
        position = source.get("position")
        require(isinstance(position, dict) and isinstance(source.get("law"), str)
                and isinstance(position.get("articleKey"), str)
                and isinstance(position.get("path"), list)
                and len(position["path"]) in (1, 2)
                and all(type(n) is int and n > 0 for n in position["path"]),
                "invalid printed source position")
        location = (source["law"], position["articleKey"], tuple(position["path"]))
        require(location not in locations, "repeated printed source position")
        seen.add(identity)
        locations.add(location)
        rows.append(row)
    require(rows, "empty selected edition")
    # A batch includes the context-bearing sentence when it is supported by
    # this registered roster. Never accept the same text at another position.
    indexed = {r["source"]["identity"]:r["source"] for r in rows}
    for row in rows:
        for entry in row.get("competitionReview",[]):
            ctx=entry.get("context")
            if ctx is None:continue
            other=indexed.get(ctx["identity"])
            require(other is not None and other["position"]==ctx["position"] and
                    other["quotation"]==ctx["quotation"] and
                    other["edition"]==row["source"]["edition"] and other["law"]==row["source"]["law"],
                    "competition context absent or disjoint from selected registry")
    return rows


def checked_edition(stdout, edition):
    return checked_values((json.loads(line) for line in stdout.splitlines()), edition)


def checked_workbench(data, edition, law, mismatch):
    """Same decoded-row gate for both independently authenticated custody envelopes."""
    rows=checked_values((row for group in data.get("groups", [])
                         for row in group.get("syntaxRows", [])), edition)
    require(all(row["source"].get("law")==law for row in rows), mismatch)
    return len(rows)


def render_selected(row, index, revision, language, source, artifact):
    workbench = dict(sourceRef=revision, groups=[dict(syntaxRows=[row])],
                     staticSelection=dict(source=source, artifact=artifact))
    project(workbench, index, language)
    return workbench


def revision(root):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=root, encoding="utf-8").strip()
    require(not git("status", "--porcelain", "--untracked-files=no"), "review requires a clean tracked checkout")
    return git("rev-parse", "HEAD")


def select_packet(directory, source, artifact, edition, provision, index, language, root=ROOT, *, norm_provider=None):
    head = revision(root)
    owners = catalog(root)
    current = snapshot(root, owners, generate(owners))
    archive = archive_signature(root)
    require(not index.get("dirty") and index.get("commit") == head, "terminology index mismatch")
    data, count = checked_packet(directory, source, artifact, current, archive)
    require(count == len(owners), "wrong owner roster")
    # Seal the exact approved bytes in a fresh private directory before invoking Lean.
    # No law author file or per-edition generated module is compiled here.
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    targets=["CnLawNormVerify.ReviewCompetitionSelection","CnLawNormVerify.ReviewPacketSelection","CnLaw.Generated.Corpus.Constitution"]
    if norm_provider is not None:
        require(norm_provider.edition==edition,"Norm edition mismatch")
        targets += ["CnLawNormVerify.ReviewNormSelection",*norm_provider.modules()]
    subprocess.run(["lake","build",*targets],cwd=root,env=env,check=True)
    with tempfile.TemporaryDirectory(prefix="cnlaw-selected-review-") as temp:
        packet = Path(temp) / "law.bin"
        packet.write_bytes(data)
        driver="CnLawNormVerify/SelectedReviewCommand.lean"
        if norm_provider is not None:
            from review_norm_provider import render_packet_driver
            driver=str(Path(temp)/"NormSelected.lean")
            Path(driver).write_text(render_packet_driver(norm_provider),"utf8")
        result = subprocess.run(["lake", "env", "lean", "-j1", "--run", driver, str(packet), str(count), edition, provision if provision is not None else "--all-provisions"],
                                cwd=root, env=env, check=True, stdout=subprocess.PIPE, encoding="utf-8")
        rows = checked_edition(result.stdout, edition) if provision is None else [checked_row(result.stdout, edition, provision)]
    now = catalog(root)
    # The same snapshot also includes every independent archive input.
    require(revision(root) == head and snapshot(root, now, generate(now)) == current, "sources changed during review")
    workbench = dict(sourceRef=head, groups=[dict(syntaxRows=rows)],
                     staticSelection=dict(source=source, artifact=artifact))
    from review_norm_candidates import validate_norm_rows
    validate_norm_rows(rows,norm_provider)
    if norm_provider is not None:
        from review_norm_provider import descriptor
        workbench["normSelection"]=descriptor(norm_provider)
    project(workbench, index, language)
    return workbench


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="verified static-batch result directory")
    parser.add_argument("terminology", type=Path, help="same-clean-commit terminology index")
    parser.add_argument("output", type=Path, help="new selected review workbench JSON")
    parser.add_argument("--approved-source", required=True)
    parser.add_argument("--approved-artifact", required=True)
    parser.add_argument("--edition", required=True, help="exact registered edition reference key")
    selected = parser.add_mutually_exclusive_group(required=True)
    selected.add_argument("--provision", help="stable logical provision identity (not printed label)")
    selected.add_argument("--all-provisions", action="store_true", help="all registered authored sources in one selected edition")
    parser.add_argument("--review-language", choices=LANGUAGES, required=True)
    args = parser.parse_args()
    require(args.output.resolve() != args.terminology.resolve() and args.output.resolve() not in {(args.packet / "receipt.json").resolve(), (args.packet / "law.bin").resolve()}, "output must be separate")
    index = json.loads(args.terminology.read_text("utf-8"))
    workbench = select_packet(args.packet, args.approved_source, args.approved_artifact, args.edition, args.provision, index, args.review_language)
    with args.output.open("x", encoding="utf-8") as stream:
        json.dump(workbench, stream, ensure_ascii=False, separators=(",", ":"))
        stream.write("\n")


if __name__ == "__main__":
    main()
