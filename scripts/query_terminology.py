"""AI: Refresh the terminology index explicitly; querying it never starts Lean."""
from __future__ import annotations

import argparse
import unicodedata
from datetime import date
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from law_departments import DEPT_SPECS
from lean_module_path import valid_module_name
from source_windows import Observation, active_at
from review_source_explanations import reuse_fact, render_reuse, LANGUAGES


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], text=True, encoding="utf-8").strip()


def attach_term_references(entries: list[dict], term_modules: dict[str, str]) -> list[dict]:
    """Offer imports for real compiled declarations, including explicit segmented exports."""
    return [
        {**entry, "reuse": {"import": f"import {term_modules[entry['id']]}",
                            "use_term": f"use_term {entry['id']}"}}
        if entry["id"] in term_modules else entry
        for entry in entries
    ]


def refresh(path: Path, modules: list[str], *, from_compiled: bool = False) -> None:
    if any(not (m == "CnLaw" or m.startswith("CnLaw.")) or not valid_module_name(m) for m in modules):
        raise ValueError("expected a CnLaw module name")
    revision = git("rev-parse", "HEAD")
    dirty = bool(git("status", "--porcelain", "--", "CnLaw", "CnLaw.lean", "lakefile.toml", "lake-manifest.json"))
    if not from_compiled:
        subprocess.run(["lake", "build", *modules], check=True, stdout=sys.stderr)
    source = "".join(f"import {m}\n" for m in modules) + (
        """import CnLaw.Kernel.Syntax.Article
open Lean CnLaw.Syntax
run_cmd do
  let env ← getEnv
  let index := terminology_index
  let mut seen : Std.HashSet Name := {}
  let mut owners : Std.HashMap String String := {}
  for entry in index do
    let name := entry.term.declaration
    if !entry.declaresTerm || seen.contains name then continue
    seen := seen.insert name
    let some declaration := env.find? name | continue
    if !declaration.type.isConstOf ``Terminology.TermId then continue
    let some idx := env.getModuleIdxFor? name | continue
    owners := owners.insert name.toString env.header.moduleNames[idx]!.toString
  let contents := terminologySearchJson index node_competition_reports lexical_catalogue article_review_projections
  let some output ← IO.getEnv "CNLAW_TERMINOLOGY_EXPORT_FILE"
    | throwError "missing terminology export path"
  let handle ← IO.FS.Handle.mk output .write
  for key in ["entries", "lexicalDefinitions", "fieldReferences", "nodeCompetitionProofs"] do
    let .ok results := (contents.getObjVal? key >>= (·.getArr?))
      | throwError "missing terminology export collection {key}"
    handle.putStrLn (Json.mkObj [("section", toJson key)]).compress
    for row in results do
      let owner := if key == "entries" then
        (row.getObjValAs? String "id").toOption.bind owners.get?
        else none
      handle.putStrLn (Json.mkObj (("record", row) :: owner.toList.map
        (fun name => ("owner", toJson name)))).compress
  handle.flush
"""
    )
    # Lean diagnostics and the index are different outputs. Keep diagnostics visible.
    with tempfile.TemporaryDirectory(prefix="cnlaw-terminology-") as staging:
        data_file = Path(staging) / "export.jsonl"
        subprocess.run(
            ["lake", "env", "lean", "-Dlinter.deprecated.module=false", "--stdin"],
            input=source, encoding="utf-8", stdout=sys.stderr, check=True,
            env={**os.environ, "CNLAW_TERMINOLOGY_EXPORT_FILE": str(data_file)},
        )
        if not data_file.is_file():
            raise ValueError("Lean finished without producing a terminology export")
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".terminology-exchange-", dir=path.parent) as output:
            candidate = Path(output) / "catalogue.json"
            with data_file.open(encoding="utf-8") as raw, candidate.open("w", encoding="utf-8") as sink:
                write_terminology_exchange(raw, sink, revision, dirty, modules)
            if git("rev-parse", "HEAD") != revision:
                raise ValueError("HEAD changed while exporting")
            candidate.replace(path)


def write_terminology_exchange(raw, sink, revision: str, dirty: bool, modules: list[str]) -> None:
    """Validate the Lean stream, keeping only identity sets and one rich row in memory."""
    required = ("entries", "lexicalDefinitions", "fieldReferences", "nodeCompetitionProofs")
    sink.write(json.dumps({"commit": revision, "dirty": dirty, "modules": modules})[:-1])
    count = 0
    seen = set()
    first = True
    for line in raw:
        event = json.loads(line)
        if "section" in event:
            if set(event) != {"section"} or count >= len(required) or event["section"] != required[count]:
                raise ValueError("Invalid terminology export section order")
            if count:
                sink.write("]")
            sink.write(",\n" + json.dumps(event["section"]) + ":[")
            count += 1
            seen.clear()
            first = True
            continue
        if not count or "record" not in event or set(event) - {"record", "owner"}:
            raise ValueError("Invalid terminology export record")
        section = required[count - 1]
        row = event["record"]
        if section in {"entries", "lexicalDefinitions"}:
            key = row["id" if section == "entries" else "definition"]
            if key in seen:
                raise ValueError(f"Duplicate terminology export identity: {key}")
            seen.add(key)
        if section == "entries":
            names = [model["model"] for model in row["models"]]
            if len(names) != len(set(names)):
                raise ValueError(f"{row['id']}: duplicate candidate identity")
            if any(not model["proposal"].strip() for model in row["models"]):
                raise ValueError(f"{row['id']}: candidate without a proposal")
            if (owner := event.get("owner")) is not None:
                if not valid_module_name(owner):
                    raise ValueError(f"{row['id']}: invalid compiled owner module")
                row = attach_term_references([row], {row["id"]: owner})[0]
        elif "owner" in event:
            raise ValueError("Only terminology entries can declare a reusable module")
        sink.write(("" if first else ",") + "\n" + json.dumps(row, ensure_ascii=False))
        first = False
    if count != len(required):
        raise ValueError("Lean returned an incomplete terminology export")
    sink.write("]}\n")


def date_key(value: str) -> int:
    day = date.fromisoformat(value)
    if day.isoformat() != value:
        raise ValueError("date must be in YYYY-MM-DD format")
    return day.year * 10000 + day.month * 100 + day.day


def legal_observation(effective_on: str | None, effective_tick: int | None = None,
                      time_basis: str | None = None) -> int | Observation | None:
    if (effective_tick is None) != (time_basis is None) or (
            effective_tick is not None and (effective_on is None or type(effective_tick) is not int
                                            or effective_tick < 0 or not isinstance(time_basis, str)
                                            or not time_basis.strip())):
        raise ValueError("a normalized tick requires a legal date and explicit time basis")
    day = date_key(effective_on) if effective_on is not None else None
    return Observation(day, effective_tick, time_basis) if effective_tick is not None else day


def source_status(row: dict, day: int | Observation) -> str:
    windows = [record["window"] for record in row.get("recordedWindows", [])]
    statuses = [active_at(window, day) for window in windows]
    active = statuses.count(True)
    if active > 1:
        return "ambiguous"
    if active == 1:
        if any(w is not None and state is None for w, state in zip(windows, statuses)):
            return "unknown"
        required = row.get("requiredWindow")
        if required is not None:
            context = active_at(required, day)
            if context is None:
                return "unknown"
            if context is False:
                return "outside-required-context"
        return "recorded-in-force"
    return "unknown" if not windows or None in statuses else "outside-recorded-windows"


# AI: Decode only the registered PRC identifier format; pending sources stay unclassified.
REGISTERED_CN_SOURCE = re.compile(r"cn_([0-9]{2})_[0-9]{3}:")
DEPARTMENTS_BY_CODE = {code: english for _, english, code in DEPT_SPECS}
DEPARTMENT_FILTERS = {name.casefold(): english for zh, english, code in DEPT_SPECS
                      for name in (zh, english, code)}


def source_scope(row: dict) -> tuple[str | None, str | None]:
    match = REGISTERED_CN_SOURCE.match(row.get("source", ""))
    return ("CN", DEPARTMENTS_BY_CODE.get(match[1])) if match else (None, None)


def lexical_match(definition: dict, query: str) -> bool:
    return any(isinstance(value, str) and value.casefold() == query.casefold()
               for value in (definition.get("definition"), definition.get("pinyin"),
                             definition.get("english"), definition.get("chinese")))


def definition_history(entry: dict, day: int | Observation | None, edition: str | None) -> dict:
    """One declaration, its recorded windows, and only its defining locations."""
    origins = entry.get("printedDefinitions")
    if origins is None:
        origins = [{**entry, "source": source} for source in
                   entry.get("printedSources", [entry.get("source", "")])]
    by_edition = {}
    for origin in origins:
        parts = origin["source"].rsplit(":", 3)
        if len(parts) == 4 and parts[0] == entry.get("source", "").rsplit(":", 3)[0]:
            by_edition.setdefault(parts[1], []).append(origin)
    history = []
    for record in entry.get("recordedWindows", []):
        key = record.get("edition")
        locations = by_edition.get(key, [])
        item = {**record, "locationStatus": "unique" if len(locations) == 1 else
                "ambiguous" if locations else "unrecorded"}
        if len(locations) == 1:
            item.update({field: locations[0][field] for field in
                         ("source", "quotation", "firstToken", "tokenCount", "sourceSegments")
                         if field in locations[0]})
        history.append(item)
    if edition is None and day is None:
        return {"definitionHistory": history, "selectionStatus": "not-requested"}
    if edition is not None:
        candidates = [item for item in history if item["edition"] == edition]
        status = "unavailable"
    else:
        statuses = [active_at(item["window"], day) for item in history]
        candidates = [item for item, state in zip(history, statuses) if state is True]
        if len(candidates) <= 1 and (not history or None in statuses):
            return {"definitionHistory": history, "selectionStatus": "unknown"}
        status = "outside-recorded-windows"
    if len(candidates) > 1 or (candidates and candidates[0]["locationStatus"] == "ambiguous"):
        status = "ambiguous"
    elif candidates and (not candidates[0].get("edition") or
                         (candidates[0]["locationStatus"] != "unique" and
                          ("printedSources" in entry or "printedDefinitions" in entry))):
        status = "unavailable"
    elif candidates:
        return {"definitionHistory": history, "selectionStatus": "unique",
                "selectedDefinition": candidates[0]}
    return {"definitionHistory": history, "selectionStatus": status}


def lookup(index: dict, term: str, effective_on: str | None = None, *,
           country: str | None = None, department: str | None = None,
           law: str | None = None, article: str | None = None, edition: str | None = None,
           page: int = 1, page_size: int = 20,
           effective_tick: int | None = None, time_basis: str | None = None) -> dict:
    if page < 1 or not 1 <= page_size <= 100:
        raise ValueError("page must be positive and page size must be between 1 and 100")
    if edition is not None and effective_on is not None:
        raise ValueError("choose either an edition or an effective date")
    matches = [entry for entry in index["entries"]
               if term in (entry["term"], entry["id"], entry.get("definition"))
               or lexical_match(entry.get("lexical", {}), term)]
    definitions = [entry for entry in index.get("lexicalDefinitions", []) if lexical_match(entry, term)]
    filters = {}
    if country is not None:
        country = country.upper()
        filters["country"] = country
    if department is not None:
        department = DEPARTMENT_FILTERS.get(department.casefold(), department)
        filters["department"] = department
    if law is not None:
        filters["law"] = law
    if article is not None:
        filters["article"] = article
    day = legal_observation(effective_on, effective_tick, time_basis)
    if filters:
        def matches_scope(row: dict) -> bool:
            registered_country, registered_department = source_scope(row)
            return ((country is None or country == registered_country)
                    and (department is None or department == registered_department)
                    and (law is None or row.get("source", "").startswith(law + ":"))
                    and (article is None or row.get("source", "").split(":")[-2:-1] == [article]))

        scoped = []
        for row in matches:
            # With a version selector, --article addresses the definition in
            # that version. A historical use must not pull another article in.
            selected = None
            if article is not None and (edition is not None or day is not None):
                selected = definition_history(row, day, edition).get("selectedDefinition")
                if not selected or not matches_scope(selected):
                    continue
            def in_scope(item):
                if not selected:
                    return matches_scope(item)
                # A candidate can come from another sentence or paragraph.
                # Use its own checked locations, preserving the original evidence.
                if "printedSources" in item:
                    origin = definition_history(item, None, selected["edition"]).get("selectedDefinition")
                    return bool(origin and matches_scope(origin))
                return (matches_scope(item) and
                        item.get("source", "").rsplit(":", 3)[-3:-2] == [selected["edition"]])
            models = [model for model in row["models"] if in_scope(model)]
            occurrences = [item for item in row.get("occurrences", []) if in_scope(item)]
            if selected or matches_scope(row) or models or occurrences:
                scoped.append({**row, "models": models, "totalCandidateCount": len(row["models"]),
                               **({"occurrences": occurrences} if "occurrences" in row else {})})
        matches = scoped
    def page_occurrences(row: dict) -> dict:
        row = {**row, **definition_history(row, day, edition)}
        if "occurrences" not in row:
            return row
        start = (page - 1) * page_size
        occurrences = row["occurrences"]
        return {**row, "occurrenceCount": len(occurrences), "occurrencePage": page,
                "occurrencePageSize": page_size, "occurrences": occurrences[start:start + page_size]}

    result = {"commit": index["commit"], "dirty": index["dirty"], "modules": index["modules"],
              "query": term, "found": bool(matches or (definitions and not filters)), **filters,
              **({"lexicalDefinitions": definitions} if definitions else {})}
    if edition is not None:
        result["edition"] = edition
    if effective_on is None:
        return {**result, "matches": [page_occurrences({**row, "candidateCount": len(row["models"])})
                                      for row in matches]}
    dated = []
    for row in matches:
        models = [{**m, "recordedSourceStatus": source_status(m, day)} for m in row["models"]]
        # Keep the full catalogue, including unknowns and inactive origins. Publication
        # provenance is not an applicability decision at a different occurrence.
        occurrences = [{"recordedSourceStatus": source_status(item, day), **item}
                       for item in row.get("occurrences", [])]
        dated.append({**row, "recordedSourceStatus": source_status(row, day), "models": models,
                      **({"occurrences": occurrences} if "occurrences" in row else {}),
                      "candidateCount": len(models),
                      "inForceSourceCandidateCount": sum(
                          m["recordedSourceStatus"] == "recorded-in-force" for m in models)})
    return {**result, "effectiveOn": effective_on,
            **({"effectiveTick": effective_tick, "timeBasis": time_basis} if effective_tick is not None else {}),
            "matches": [page_occurrences(row) for row in dated]}


def with_review_language(result: dict, language: str | None) -> dict:
    """Render discovery provenance, not legal applicability or a selected reading."""
    if language is None:
        return result
    def explain(entry: dict, occurrence: dict) -> dict:
        fact = reuse_fact(entry, occurrence)
        if fact is None:
            return occurrence
        return {**occurrence, "reviewExplanation": render_reuse(fact, language)}
    return {**result, "reviewLanguage": language, "matches": [
        {**entry, **({"occurrences": [explain(entry, item) for item in entry["occurrences"]]}
                     if "occurrences" in entry else {})}
        for entry in result.get("matches", [])]}


def lookup_references(index: dict, field: str, target: str, page: int, page_size: int,
                      target_quotation: str | None = None) -> dict:
    """Find actual references to a generated field at its exact source anchor."""
    if "fieldReferences" not in index:
        raise ValueError("index has no typed references; run once with --refresh")
    rows = [row for row in index["fieldReferences"]
            if row["field"] == field and row["target"]["location"] == target]
    if target_quotation is not None:
        rows = [row for row in rows if row["target"]["quotation"] == target_quotation]
    elif len({row["target"]["quotation"] for row in rows}) > 1:
        raise ValueError("this location has more than one quoted target; add --target-quotation")
    start = (page - 1) * page_size
    return {"commit": index["commit"], "field": field, "target": target,
            "count": len(rows), "page": page, "pageSize": page_size,
            "references": rows[start:start + page_size]}


def check_new_models(base: dict, proposed: dict) -> list[str]:
    """Require proofs for new pairs and preserve proved pairs that still compete."""
    if base["modules"] != proposed["modules"]:
        raise ValueError("compare indexes exported from the same module set")
    if base["dirty"]:
        raise ValueError("the comparison baseline must be a clean commit")
    prior = {
        entry["id"]: {m["model"] for m in entry["models"] if "parallelRole" not in m}
        for entry in base["entries"]
    }
    parallel_roles = {"classification", "relation", "admissibility", "inference"}
    prior_pairs = {
        entry["id"]: {
            frozenset((model["model"], proof["baseline"]))
            for model in entry["models"]
            for proof in model.get("differenceProofs", [])
            if proof.get("term") == entry["id"] and proof.get("baseline")
            and proof.get("proposed") == model["model"]
        }
        for entry in base["entries"]
    }
    problems = []
    for entry in proposed["entries"]:
        existing = prior.get(entry["id"], set())
        names = [m["model"] for m in entry["models"]]
        current_keys = set(names)
        if len(names) != len(current_keys):
            problems.append(f"{entry['id']}: duplicate candidate identity")
        competing_keys = {m["model"] for m in entry["models"] if "parallelRole" not in m}
        fresh = competing_keys - existing
        compared_pairs: set[frozenset[str]] = set()
        for model in entry["models"]:
            key = model["model"]
            proofs = model.get("differenceProofs", [])
            if "parallelRole" in model:
                nodes = model.get("sourceNodes")
                if (model["parallelRole"] not in parallel_roles or not isinstance(nodes, list)
                        or not nodes or any(not isinstance(node, str) or not node for node in nodes)):
                    problems.append(f"{key}: parallel judgment must name its role and source nodes")
                if key in existing or proofs or model.get("comparedWith") or model.get("node"):
                    problems.append(f"{key}: a competitive judgment cannot be relabelled as parallel")
                continue
            available = competing_keys - {key}
            if unknown := sorted(set(model.get("comparedWith", [])) - available):
                problems.append(f"{key}: comparison refers to unknown candidates: {', '.join(unknown)}")
            if (proofs or (key in fresh and existing & available)) and not model.get("distinction", "").strip():
                problems.append(f"{key}: explain why the existing models do not suffice")
            covered = set()
            for proof in proofs:
                older = proof.get("baseline")
                if (older not in available or proof.get("proposed") != key
                        or proof.get("term") != entry["id"]):
                    problems.append(f"{key}: counterexample must name this term, this model and a real candidate")
                else:
                    covered.add(older)
                    compared_pairs.add(frozenset((key, older)))
            if key in fresh and (missing := sorted((existing & available) - covered)):
                problems.append(f"{key}: missing typed counterexamples against: {', '.join(missing)}")
        missing_proofs = prior_pairs.get(entry["id"], set()) - compared_pairs
        for pair in sorted(tuple(sorted(pair)) for pair in missing_proofs if pair <= current_keys):
            problems.append(f"{entry['id']}: removed typed counterexample between {' and '.join(pair)}")
        for i, left in enumerate(sorted(fresh)):
            for right in sorted(fresh)[i + 1:]:
                if frozenset((left, right)) not in compared_pairs:
                    problems.append(f"{entry['id']}: missing typed counterexample between {left} and {right}")
    return problems


def review_new_models(base: dict, proposed: dict) -> dict:
    """Build the independent review packet from the baseline, not an author's checklist."""
    prior = {row["id"]: row["models"] for row in base["entries"]}
    rows = []
    for row in proposed["entries"]:
        earlier = prior.get(row["id"], [])
        known_ids = {model["model"] for model in earlier}
        for model in row["models"]:
            if model["model"] not in known_ids:
                rows.append({
                    "term": row["term"], "termId": row["id"],
                    "priorCandidates": earlier, "newCandidate": model,
                })
    return {"baseCommit": base["commit"], "proposedCommit": proposed["commit"],
            "proposedDirty": proposed["dirty"], "modules": proposed["modules"], "newModels": rows}


def check_new_term_names(base: dict, proposed: dict, distinctions: list[dict]) -> list[str]:
    """Flag same-spelled registrations, without conflating term IDs or deciding meaning."""
    if not isinstance(distinctions, list):
        raise ValueError("term name distinctions must be a list")
    reasons = {}
    for distinction in distinctions:
        if not isinstance(distinction, dict):
            raise ValueError("invalid term name distinction")
        ids, why = distinction.get("ids"), distinction.get("reason")
        if (not isinstance(ids, list) or len(ids) != 2 or
                any(not isinstance(key, str) or not key.strip() for key in ids) or ids[0] == ids[1] or
                not isinstance(why, str) or not why.strip()):
            raise ValueError("a name distinction requires two different term IDs and a nonempty reason")
        pair = tuple(sorted(ids))
        if pair in reasons:
            raise ValueError(f"duplicate name distinction for {pair}")
        reasons[pair] = why

    def spelling(row: dict) -> str:
        return unicodedata.normalize("NFC", row["term"].strip())

    old_registrations = {(row["id"], spelling(row)) for row in base["entries"]}
    # Read the baseline even for IDs removed in this change: replacing an old
    # ID with a second definition of the same object is not an escape hatch.
    by_name: dict[str, set[str]] = {}
    for row in [*base["entries"], *proposed["entries"]]:
        by_name.setdefault(spelling(row), set()).add(row["id"])
    unchecked = set()
    for row in proposed["entries"]:
        current = row["id"]
        name = spelling(row)
        if (current, name) in old_registrations or not row.get("reuse"):
            continue
        for other in by_name[name] - {current}:
            pair = tuple(sorted((current, other)))
            if pair not in reasons:
                unchecked.add((name, *pair))
    return [
        f"{name}: {a} and {b} are separate IDs with the same spelling. "
        "Reuse the existing term if they refer to the same object; otherwise record the distinction."
        for name, a, b in sorted(unchecked)
    ]


def source_search(term: str, page: int, page_size: int) -> dict:
    """AI: Find literal source candidates without requiring an index or building Lean."""
    if not term.strip() or any(char in term for char in ("\0", "\r", "\n")):
        raise ValueError("provide a nonempty, single-line source search term")
    result = subprocess.run(
        ["git", "grep", "--no-color", "--untracked", "-F", "-I", "-n", "-z",
         "-e", term, "--", ":(glob)CnLaw/Semantics/**/*.lean", ":(glob)CnLaw/Kernel/Syntax/**/*.lean"],
        capture_output=True, encoding="utf-8",
    )
    if result.returncode not in (0, 1):
        raise ValueError(result.stderr.strip() or "git grep failed")
    matches = []
    for line in result.stdout.split("\n"):
        if line:
            path, number, source = line.split("\0", 2)
            matches.append({"file": path, "line": int(number), "source": source})
    start = (page - 1) * page_size
    return {"kind": "literal-source-hints", "authoritative": False,
            "scope": "Visible Lean source under CnLaw/Semantics and CnLaw/Kernel/Syntax; not a compiled terminology index.",
            "note": "No literal hits does not establish uniqueness or absence. "
                    "Run the full compiled comparison for new exports, renames, or competing models.",
            "term": term, "matchCount": len(matches), "page": page, "pageSize": page_size,
            "matches": matches[start:start + page_size]}


def require_full_snapshot(index: dict, expected_commit: str) -> None:
    """AI: Validate a trusted artifact's scope, provenance metadata, and lookup schema."""
    if (not isinstance(index, dict) or index.get("commit") != expected_commit
            or index.get("dirty") is not False or index.get("modules") != ["CnLaw"]):
        raise ValueError("expected a clean full terminology index for the exact requested commit")
    from term_binding_index import require_collections
    require_collections({key for key, value in index.items() if isinstance(value, list)})



def lookup_database(path: Path, revision: str, term: str, effective_on: str | None = None,
                    **options) -> dict:
    from term_binding_index import binding_reader

    scoped = any(options.get(key) is not None for key in ("country", "department", "law", "article"))
    # Location filtering remains in lookup, including exact selected editions,
    # required windows and moved article locations. Only prune by instrument:
    # definition_history rejects printed origins from a different instrument.
    law = options.get("law")
    department = options.get("department")
    country = options.get("country")
    prefix = None
    if law is not None:
        prefix = law + ":"
    elif department is not None:
        normalized = DEPARTMENT_FILTERS.get(department.casefold(), department)
        code = next((code for code, name in DEPARTMENTS_BY_CODE.items() if name == normalized), None)
        if code is not None:
            prefix = "cn_" + code + "_"
    elif country is not None and country.upper() == "CN":
        prefix = "cn_"
    with binding_reader(path, revision) as catalog:
        result = lookup(catalog.matching_snapshot(term, include_occurrences=scoped,
                                                  source_prefix=prefix),
                        term, effective_on, **options)
        if not scoped:
            page, size = options.get("page", 1), options.get("page_size", 20)
            day = legal_observation(effective_on, options.get("effective_tick"), options.get("time_basis"))
            for entry in result["matches"]:
                if "occurrences" not in entry:
                    continue
                count, values = catalog.occurrence_page(entry["id"], (page - 1) * size - 1, size)
                if day is not None:
                    values = [{"recordedSourceStatus": source_status(row, day), **row} for row in values]
                entry["occurrenceCount"] = count
                entry["occurrences"] = values
        return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, default=Path(".lake/terminology.json"))
    parser.add_argument("--require-full-at", metavar="SHA",
                        help="require a trusted clean full lookup artifact at the exact Git commit")
    parser.add_argument("--source-search", action="store_true",
                        help="find literal source hints without building Lean (not a uniqueness check)")
    parser.add_argument("--before-article", metavar="KEY",
                        help="search earlier articles in the exact registered law and edition")
    parser.add_argument("--before-paragraph", type=int, metavar="N",
                        help="also include earlier paragraphs of the current article")
    parser.add_argument("--also", action="append", default=[], metavar="TERM",
                        help="search an additional candidate in the same pass (repeatable)")
    parser.add_argument("--edition", metavar="YYYY-MM-DD",
                        help="exact definition edition or archive edition for --before-article")
    parser.add_argument("--compiled-syntax", type=Path, action="append", default=[],
                        help="optional compiled sentence JSON for exact node locations")
    parser.add_argument("--refresh", action="store_true", help="rebuild and export an index")
    parser.add_argument("--module", action="append", help="limit the refresh to named modules")
    parser.add_argument("--from-compiled", action="store_true",
                        help="skip building only after verification has built this exact checkout")
    parser.add_argument("--check-new-against", type=Path,
                        help="check new term registrations and models against a clean baseline index")
    parser.add_argument("--name-distinctions", type=Path,
                        help="override the repository's terminology name distinctions for the check")
    parser.add_argument("--expected-base", help="reject a baseline with a different commit SHA")
    parser.add_argument("--at", help="legal date (YYYY-MM-DD); report recorded source validity")
    parser.add_argument("--tick", type=int, help="explicit normalized tick within the declared legal time basis")
    parser.add_argument("--time-basis", help="exact legal time basis of a normalized tick")
    parser.add_argument("--country", help="country code of the registered source, e.g. CN")
    parser.add_argument("--department", help="legal department of the source, e.g. 宪法, Constitution or 01")
    parser.add_argument("--law", help="exact registered law identifier")
    parser.add_argument("--article", help="with --edition or --at, require the selected definition in this article; otherwise search all recorded locations")
    parser.add_argument("--review-language", choices=LANGUAGES,
                        help="render term reuse provenance in the selected display language")
    parser.add_argument("--page", type=int, default=1, help="page of source occurrences")
    parser.add_argument("--page-size", type=int, default=20, help="source occurrences per page (1–100)")
    parser.add_argument("--references-to-field", nargs=2, metavar=("FIELD", "TARGET"),
                        help="find compiled field references by exact field and target source location")
    parser.add_argument("--target-quotation", help="exact quoted target when several anchors share a location")
    parser.add_argument("term", nargs="?")
    args = parser.parse_args()
    if args.review_language and (not args.term or args.source_search or args.before_article
                                 or args.references_to_field or args.check_new_against):
        parser.error("--review-language requires a compiled index term lookup")
    if args.page < 1 or not 1 <= args.page_size <= 100:
        parser.error("page must be positive and page size must be between 1 and 100")
    if args.before_article is not None:
        if not (args.term and args.law and args.edition) or any((
                args.source_search, args.refresh, args.module, args.from_compiled,
                args.check_new_against, args.name_distinctions, args.expected_base,
                args.at, args.country, args.department, args.article,
                args.references_to_field, args.target_quotation)):
            parser.error("--before-article requires TERM, --law and --edition; run separately")
        try:
            from earlier_term_occurrences import search, search_many
            if date.fromisoformat(args.edition).isoformat() != args.edition:
                raise ValueError("expected an ISO edition date")
            syntax = []
            for artifact in args.compiled_syntax:
                rows = json.loads(artifact.read_text(encoding="utf-8"))
                if not isinstance(rows, list):
                    raise ValueError("compiled syntax must contain a list of sentence projections")
                syntax.extend(rows)
            exports = None
            if args.require_full_at:
                if args.index.suffix == ".sqlite":
                    from term_binding_index import binding_reader
                    with binding_reader(args.index, args.require_full_at) as catalog:
                        exports = [entry for term in dict.fromkeys((args.term, *args.also))
                                   for entry in catalog.matching_snapshot(
                                       term, include_occurrences=False)["entries"]]
                else:
                    index = json.loads(args.index.read_text(encoding="utf-8"))
                    require_full_snapshot(index, args.require_full_at)
                    exports = index["entries"]
            options = dict(page=args.page, page_size=args.page_size, syntax=syntax,
                           exports=exports, before_paragraph=args.before_paragraph)
            result = (search_many([args.term, *args.also], args.law, args.edition, args.before_article,
                                  **options) if args.also else
                      search(args.term, args.law, args.edition, args.before_article, **options))
            print(json.dumps(result, ensure_ascii=False, indent=2))
        except (OSError, AssertionError, ValueError, KeyError, TypeError) as error:
            parser.error(str(error) or "registered archive failed verification")
        return
    if args.edition is not None and (not args.edition or not args.term or args.at or args.source_search):
        parser.error("--edition requires an indexed term and cannot be combined with --at or --source-search")
    if args.compiled_syntax or args.also or args.before_paragraph is not None:
        parser.error("--compiled-syntax, --also and --before-paragraph require --before-article")
    if args.source_search:
        if args.term is None or any((
                args.require_full_at, args.refresh, args.module, args.from_compiled, args.check_new_against,
                args.name_distinctions, args.expected_base, args.at, args.country, args.department,
                args.law, args.article, args.references_to_field, args.target_quotation)):
            parser.error("--source-search requires a term and only supports pagination")
        try:
            print(json.dumps(source_search(args.term, args.page, args.page_size),
                             ensure_ascii=False, indent=2))
        except ValueError as error:
            parser.error(str(error))
        return
    if (args.at or args.country or args.department or args.law or args.article) and args.term is None:
        parser.error("date and scope filters require a term")
    if args.target_quotation is not None and not args.references_to_field:
        parser.error("--target-quotation requires --references-to-field")
    if args.references_to_field and (args.term is not None or args.check_new_against):
        parser.error("run the field-reference lookup separately from term lookup or comparison")
    if args.at or args.tick is not None or args.time_basis is not None:
        try:
            legal_observation(args.at, args.tick, args.time_basis)
        except ValueError as error:
            parser.error(str(error))
        if args.tick is not None and (args.source_search or args.references_to_field or args.term is None):
            parser.error("precise effective time requires the compiled term lookup")
    if args.index.suffix == ".sqlite":
        if (args.term is None or not args.require_full_at or
                any((args.refresh, args.module, args.from_compiled, args.check_new_against,
                     args.name_distinctions, args.expected_base, args.references_to_field))):
            parser.error("SQLite term lookup requires a term and --require-full-at; "
                         "use the JSON exchange file for export or bulk comparison")
        try:
            answer = lookup_database(args.index, args.require_full_at, args.term, args.at,
                                     country=args.country, department=args.department, law=args.law,
                                     article=args.article, edition=args.edition, page=args.page, page_size=args.page_size,
                                     effective_tick=args.tick, time_basis=args.time_basis)
        except (ValueError, OSError) as error:
            parser.error(str(error))
        print(json.dumps(with_review_language(answer, args.review_language), ensure_ascii=False, indent=2))
        return
    snapshot = None
    if args.require_full_at:
        if (args.term is None and not args.references_to_field) or args.refresh:
            parser.error("--require-full-at only validates an existing index for lookup")
        if not re.fullmatch(r"[a-f0-9]{40}", args.require_full_at):
            parser.error("--require-full-at requires a full 40-character Git commit")
        try:
            snapshot = json.loads(args.index.read_text(encoding="utf-8"))
            require_full_snapshot(snapshot, args.require_full_at)
        except (OSError, ValueError) as error:
            parser.error(str(error))
    if args.refresh:
        refresh(args.index, args.module or ["CnLaw"], from_compiled=args.from_compiled)
    if args.name_distinctions and not args.check_new_against:
        parser.error("--name-distinctions requires --check-new-against")
    if args.expected_base and not args.check_new_against:
        parser.error("--expected-base requires --check-new-against")
    if args.check_new_against:
        if args.term:
            parser.error("run the review comparison separately from a term lookup")
        base = json.loads(args.check_new_against.read_text(encoding="utf-8"))
        proposed = json.loads(args.index.read_text(encoding="utf-8"))
        if args.expected_base and base["commit"] != args.expected_base:
            parser.error("the baseline index does not match the expected commit")
        distinctions_file = args.name_distinctions or (Path(__file__).resolve().parents[1] /
                                                       "docs/review/terminology-name-distinctions.json")
        try:
            distinctions = json.loads(distinctions_file.read_text(encoding="utf-8")) if (
                args.name_distinctions or distinctions_file.exists()) else []
            errors = check_new_models(base, proposed) + check_new_term_names(base, proposed, distinctions)
        except (OSError, ValueError) as error:
            parser.error(str(error))
        print(json.dumps(review_new_models(base, proposed), ensure_ascii=False, indent=2))
        if errors:
            parser.exit(1, "\n".join(errors) + "\n")
    if args.references_to_field:
        if not args.index.is_file():
            parser.error("index not found; run once with --refresh")
        try:
            result = lookup_references(snapshot or json.loads(args.index.read_text(encoding="utf-8")),
                                       *args.references_to_field, args.page, args.page_size, args.target_quotation)
        except ValueError as error:
            parser.error(str(error))
        print(json.dumps(result, ensure_ascii=False, indent=2))
    elif args.term is not None:
        if not args.index.is_file():
            parser.error("index not found; use --source-search TERM for unverified source hints, "
                         "or --refresh to build a compiled index")
        answer = lookup(snapshot or json.loads(args.index.read_text(encoding="utf-8")), args.term, args.at,
                        country=args.country, department=args.department, law=args.law,
                        article=args.article, edition=args.edition, page=args.page, page_size=args.page_size,
                        effective_tick=args.tick, time_basis=args.time_basis)
        print(json.dumps(with_review_language(answer, args.review_language),
                         ensure_ascii=False, indent=2))
    elif not args.refresh and not args.check_new_against:
        parser.error("provide a term or --refresh")


if __name__ == "__main__":
    main()
