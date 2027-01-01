#!/usr/bin/env python3
"""Offline diagnostic and verbatim-quote verifier for CnLawNational/N omissions.

Classifies pure upstream-blocked ``partial`` articles from
``reports/norm_verify_article_conclusions.json`` against ``CnLawNational/N``
records and pinned ``corpus/`` statutory texts without invoking Lean:

  - ``quote_only``: unverified statutory spans lie outside ``Norm.quote`` but
    already appear verbatim in the paragraph's structured fields
    (``who``/``what``/``cond``/``exc``/``when``/``amt``/``scope``).
  - ``field_miss``: unverified statutory spans are already covered by
    ``Norm.quote`` but omitted from structured fields.
  - ``both_hit``: unverified statutory spans already appear verbatim in both
    ``Norm.quote`` and structured fields; these are stale unverified spans to
    recompute or recheck, not passing articles.
  - ``total_miss``: unverified statutory spans are absent from both
    ``Norm.quote`` and structured fields.
  - ``partial_miss``: mixed cases where only part of the unverified spans
    appears in ``Norm.quote`` or structured fields.

Also provides deterministic offline validation (``--validate``) verifying that
every ``CnLawNational/N`` item for selected laws round-trips through
``format_norm_expr``, passes ``validate_norm`` paragraph-level verbatim quote
checks against pinned ``corpus/`` texts, resolves uniquely in
``independently_pinned_units``, and matches declared ``item_count`` /
``norm_count`` theorems.
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys
from typing import Any, Mapping, Sequence

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from compile_national_norms import format_norm_expr  # noqa: E402
from generation.build_norm_verify import (  # noqa: E402
    _complete_source_articles,
    independently_pinned_units,
    load_national_index,
    load_registrations,
    with_validity_snapshots,
)
from national_norm_extract import (  # noqa: E402
    art_key,
    norm_ws,
    para_full_text,
    validate_norm,
)
from national_norm_limits import ITEM, parse_rules, read_rules  # noqa: E402
from parsers import ITEM_RE, SUBITEM_RE, parse_cn_numeral  # noqa: E402

BUCKETS: tuple[str, ...] = ("quote_only", "field_miss", "both_hit", "partial_miss", "total_miss")
MATERIAL_PUNCT = "，。；：、！？（）,.!?;:"
HARD_CLAUSE_CHARS = frozenset("；;。！？!?\n")
STRUCTURED_SCALAR_FIELDS: tuple[str, ...] = ("who", "what", "when", "amt", "scope")
STRUCTURED_LIST_FIELDS: tuple[str, ...] = ("cond", "exc")


def material_text(value: str) -> str:
    """Strip whitespace and punctuation counted as non-material by NormVerify."""
    return "".join(c for c in value if not c.isspace() and c not in MATERIAL_PUNCT)


def _is_upstream_blocked_partial(article_row: Mapping[str, Any]) -> bool:
    """Return True iff a partial article has full lexical mapping and all current N records verified."""
    material = article_row.get("material", 0)
    return (
        article_row.get("status") == "partial"
        and isinstance(material, int)
        and material > 0
        and article_row.get("mapped") == material
        and article_row.get("readableRecords") is True
        and not article_row.get("unmappedSourceSpans")
        and not article_row.get("ambiguousSourceSpans")
        and article_row.get("unresolvedMappingLocation") is False
        and not article_row.get("definiteOmissions")
        and not article_row.get("uncheckedRecords")
        and bool(article_row.get("unverifiedSourceSpans"))
    )


def is_pure_upstream_blocked(article_row: Mapping[str, Any]) -> bool:
    """Return True iff a partial article is upstream-blocked without projection-pending terms."""
    return _is_upstream_blocked_partial(article_row) and not article_row.get(
        "mappedTermsPresentButUnchecked"
    )


def _subitem_prefix_ranges(item_text: str) -> list[tuple[int, int]]:
    labels: list[tuple[int, int, int]] = []
    cursor = 0
    for line in item_text.split("\n"):
        if cursor and (label := SUBITEM_RE.match(line)):
            num_match = re.search(r"\d+", label[0])
            if num_match:
                labels.append((int(num_match[0]), cursor, cursor + label.end()))
        cursor += len(line) + 1
    counts = Counter(number for number, _, _ in labels)
    return [
        (start, end)
        for number, start, end in labels
        if number > 0 and counts[number] == 1
    ]


def compute_unit_layout(
    units: Mapping[str, str],
) -> tuple[dict[str, int], dict[int, str], set[int]]:
    """Compute (unit_offsets, pos_to_para, non_material_item_prefixes) for units['0']."""
    whole = units.get("0", "")
    unit_offsets: dict[str, int] = {"0": 0}
    pos_to_para: dict[int, str] = {}
    item_prefixes: set[int] = set()
    paragraphs = [path for path in units if path != "0" and "." not in path]
    ordered = [str(i) for i in range(1, len(paragraphs) + 1)]
    if set(paragraphs) == set(ordered) and "\n".join(units[p] for p in ordered) == whole:
        offset = 0
        for path in ordered:
            unit = units[path]
            unit_offsets[path] = offset
            for idx in range(offset, offset + len(unit)):
                pos_to_para[idx] = path
            items: list[tuple[int, int, int]] = []
            cursor = 0
            for line in unit.split("\n"):
                label = ITEM_RE.match(line) if cursor else None
                if label:
                    number = parse_cn_numeral(label.group(1) or label.group(2))
                    items.append((number, cursor, label.end()))
                cursor += len(line) + 1
            counts = Counter(number for number, _, _ in items)
            for index, (number, start, prefix) in enumerate(items):
                end = items[index + 1][1] - 1 if index + 1 < len(items) else len(unit)
                child = f"{path}.{number}"
                if number and counts[number] == 1 and units.get(child) == unit[start:end]:
                    unit_offsets[child] = offset + start
                    item_prefixes.update(range(offset + start, offset + start + prefix))
                    for sub_a, sub_b in _subitem_prefix_ranges(units[child]):
                        item_prefixes.update(range(offset + start + sub_a, offset + start + sub_b))
            offset += len(unit) + 1
    return unit_offsets, pos_to_para, item_prefixes


def locate_quote_positions(
    units: Mapping[str, str],
    unit_offsets: Mapping[str, int],
    para_path: str,
    quote: str,
    *,
    require_unique: bool = False,
) -> set[int]:
    """Locate character offsets of ``quote`` within ``units['0']`` via ``units[para_path]``."""
    unit = units.get(para_path)
    start = unit_offsets.get(para_path)
    if start is None or not quote or not unit:
        return set()
    if "\n" in unit and unit.replace("\n", "") == quote:
        original = [i for i, ch in enumerate(unit) if ch != "\n"]
        return {start + pos for pos in original}
    first = unit.find(quote)
    if first < 0:
        return set()
    last = unit.rfind(quote)
    if require_unique and first != last:
        return set()
    if first == last:
        return set(range(start + first, start + first + len(quote)))
    positions: set[int] = set()
    pos = first
    while pos >= 0:
        positions.update(range(start + pos, start + pos + len(quote)))
        pos = unit.find(quote, pos + 1)
    return positions


def _structured_field_materials(rules: Sequence[Mapping[str, Any]]) -> list[str]:
    out: list[str] = []
    for rule in rules:
        for key in STRUCTURED_SCALAR_FIELDS:
            val = rule.get(key, "")
            if isinstance(val, str) and val:
                mat = material_text(val)
                if mat:
                    out.append(mat)
        for key in STRUCTURED_LIST_FIELDS:
            vals = rule.get(key, ())
            if isinstance(vals, (list, tuple)):
                for item in vals:
                    if isinstance(item, str) and item:
                        mat = material_text(item)
                        if mat:
                            out.append(mat)
    return out


def _coalesce_unverified_clauses(
    spans: Sequence[Mapping[str, Any]],
    whole: str | None,
    quoted_positions: set[int],
    pos_to_para: Mapping[int, str],
    item_prefixes: set[int],
    review_ranges: Sequence[tuple[int, int]],
) -> list[dict[str, Any]]:
    """Coalesce adjacent material spans within the same sentence/item and quote state."""
    prepared: list[dict[str, Any]] = []
    for sp in spans:
        start = int(sp["start"])
        end = int(sp["end"])
        text = str(sp["text"])
        mat = material_text(text)
        if not mat:
            continue
        if whole is not None and 0 <= start < end <= len(whole):
            mat_positions = {
                i
                for i in range(start, end)
                if not whole[i].isspace()
                and whole[i] not in MATERIAL_PUNCT
                and i not in item_prefixes
            }
            in_quote = bool(mat_positions) and (
                mat_positions <= quoted_positions
                or any(ra <= start and end <= rb for ra, rb in review_ranges)
            )
            paras = sorted({pos_to_para[i] for i in range(start, end) if i in pos_to_para})
            para = paras[0] if len(paras) == 1 else None
        else:
            in_quote = any(ra <= start and end <= rb for ra, rb in review_ranges)
            para = None
        prepared.append(
            {
                "start": start,
                "end": end,
                "text": text,
                "para": para,
                "in_quote": in_quote,
            }
        )

    if whole is None:
        return prepared

    merged: list[dict[str, Any]] = []
    for cur in prepared:
        if not merged:
            merged.append(dict(cur))
            continue
        prev = merged[-1]
        gap = whole[prev["end"] : cur["start"]]
        gap_indices = set(range(prev["end"], cur["start"]))
        same_clause = (
            prev["para"] == cur["para"]
            and prev["in_quote"] == cur["in_quote"]
            and prev["end"] <= cur["start"] <= len(whole)
            and not any(ch in HARD_CLAUSE_CHARS for ch in gap)
            and not (gap_indices & item_prefixes)
            and all(ch.isspace() or ch in "，,、：:（）" for ch in gap)
        )
        if same_clause:
            prev["end"] = cur["end"]
            prev["text"] = whole[prev["start"] : cur["end"]]
        else:
            merged.append(dict(cur))
    return merged


def classify_article_omission(
    article_row: Mapping[str, Any],
    rules: Sequence[Mapping[str, Any]],
    units: Mapping[str, str] | None = None,
) -> dict[str, Any]:
    """Classify one pure upstream-blocked partial article into one of BUCKETS."""
    spans = list(article_row.get("unverifiedSourceSpans") or ())
    review_ranges = [
        (int(r["start"]), int(r["end"]))
        for r in (article_row.get("normExtractionReview") or ())
        if isinstance(r, Mapping) and "start" in r and "end" in r
    ]

    whole: str | None = None
    quoted_positions: set[int] = set()
    pos_to_para: dict[int, str] = {}
    item_prefixes: set[int] = set()
    if units and "0" in units:
        whole = units["0"]
        unit_offsets, pos_to_para, item_prefixes = compute_unit_layout(units)
        for rule in rules:
            para_path = str(rule.get("para", ""))
            quote = str(rule.get("quote", ""))
            quoted_positions |= locate_quote_positions(units, unit_offsets, para_path, quote)

    clauses = _coalesce_unverified_clauses(
        spans,
        whole,
        quoted_positions,
        pos_to_para,
        item_prefixes,
        review_ranges,
    )

    rules_by_para: dict[str, list[Mapping[str, Any]]] = {}
    for rule in rules:
        rules_by_para.setdefault(str(rule.get("para", "")), []).append(rule)
    all_quotes_mat = [material_text(str(r.get("quote", ""))) for r in rules if r.get("quote")]
    all_fields_mat = _structured_field_materials(rules)

    clause_diagnostics: list[dict[str, Any]] = []
    for clause in clauses:
        mat = material_text(clause["text"])
        if not mat:
            continue
        para = clause.get("para")
        scoped_rules = rules_by_para.get(para, rules) if para is not None else rules
        scoped_fields = _structured_field_materials(scoped_rules) if para is not None else all_fields_mat
        if whole is None and not clause["in_quote"]:
            in_quote = any(mat in q for q in all_quotes_mat)
        else:
            in_quote = bool(clause["in_quote"])
        in_fields = any(mat in f for f in scoped_fields)
        clause_diagnostics.append(
            {
                "start": clause["start"],
                "end": clause["end"],
                "para": para,
                "text": clause["text"],
                "in_quote": in_quote,
                "in_fields": in_fields,
            }
        )

    if not clause_diagnostics:
        bucket = "partial_miss"
    elif all(c["in_quote"] and c["in_fields"] for c in clause_diagnostics):
        bucket = "both_hit"
    elif all(c["in_quote"] and not c["in_fields"] for c in clause_diagnostics):
        bucket = "field_miss"
    elif all((not c["in_quote"]) and c["in_fields"] for c in clause_diagnostics):
        bucket = "quote_only"
    elif all((not c["in_quote"]) and (not c["in_fields"]) for c in clause_diagnostics):
        bucket = "total_miss"
    else:
        bucket = "partial_miss"

    suffix = int(article_row.get("suffix", 0))
    art_str = f"{article_row['article']}_{suffix}" if suffix else str(article_row["article"])
    return {
        "law": article_row["law"],
        "edition": article_row["edition"],
        "article": art_str,
        "material": article_row["material"],
        "extracted": article_row["extracted"],
        "bucket": bucket,
        "clauses": clause_diagnostics,
    }


def _resolve_complete_source_map(root: Path) -> dict[tuple[str, str], dict[str, Any]]:
    regs = with_validity_snapshots(load_registrations(root=root))
    source_map: dict[tuple[str, str], dict[str, Any]] = {}
    for src in regs.get("sources", ()):
        if src.get("complete_text") is not None:
            source_map[(src["law"], src["edition"])] = src
    return source_map


def load_pinned_law_articles(
    law_id: str,
    root: Path = ROOT,
    *,
    edition: str | None = None,
    source_map: Mapping[tuple[str, str], dict[str, Any]] | None = None,
) -> tuple[dict[str, Any], list[Any]]:
    """Load fail-closed SHA256-verified parsed articles for ``law_id`` from ``corpus/``."""
    resolved_map = _resolve_complete_source_map(root) if source_map is None else source_map
    candidates = [
        src
        for (lid, ed), src in resolved_map.items()
        if lid == law_id and (edition is None or ed == edition)
    ]
    if len(candidates) == 1:
        src = candidates[0]
        return src, _complete_source_articles(src, root)

    manifest_path = root / "corpus" / "national" / law_id / "source.json"
    if manifest_path.is_file():
        raw = json.loads(manifest_path.read_text(encoding="utf-8"))
        meta_by_law = {m["law_id"]: m for m in load_national_index(root)}
        meta = meta_by_law.get(law_id)
        if meta is not None and isinstance(raw, dict):
            src = {
                "law": law_id,
                "edition": edition or raw.get("edition", ""),
                "effective": meta["effective_date"],
                "sha256": meta["sha256"],
                "complete_text": {
                    "manifest": f"corpus/national/{law_id}/source.json",
                    "file": raw.get("file", "articles"),
                },
            }
            return src, _complete_source_articles(src, root)
    raise ValueError(f"No pinned complete_text corpus entry found for {law_id!r} (edition={edition!r})")


def audit_repository_omissions(
    root: Path = ROOT,
    *,
    conclusions_path: Path | None = None,
    law_filter: set[str] | None = None,
) -> dict[str, Any]:
    """Classify all pure upstream-blocked partial articles in conclusions JSON."""
    resolved_conclusions = (
        root / "reports" / "norm_verify_article_conclusions.json"
        if conclusions_path is None
        else Path(conclusions_path)
    )
    payload = json.loads(resolved_conclusions.read_text(encoding="utf-8"))
    catalog = load_national_index(root)
    laws_by_s_mod = {m["module"]: m for m in catalog}
    grouped, _ = read_rules(root, laws_by_s_mod)

    rules_by_law_art: dict[tuple[str, str], list[dict[str, Any]]] = {}
    for lid, rows in grouped.items():
        for _loc, _rank, rule in rows:
            rules_by_law_art.setdefault((lid, str(rule["article"])), []).append(rule)

    source_map = _resolve_complete_source_map(root)
    parsed_cache: dict[tuple[str, str], list[Any]] = {}

    results: list[dict[str, Any]] = []
    mixed_gaps: list[dict[str, Any]] = []
    counts: Counter[str] = Counter()
    for row in payload.get("articles", ()):
        if law_filter and row.get("law") not in law_filter:
            continue
        if not _is_upstream_blocked_partial(row):
            continue
        if row.get("mappedTermsPresentButUnchecked"):
            suffix = int(row.get("suffix", 0))
            mixed_gaps.append(
                {
                    "law": row["law"],
                    "edition": row["edition"],
                    "article": f"{row['article']}_{suffix}" if suffix else str(row["article"]),
                    "mappedTermsPresentButUnchecked": row["mappedTermsPresentButUnchecked"],
                }
            )
            continue
        lid = row["law"]
        ed = row["edition"]
        suffix = int(row.get("suffix", 0))
        art_str = f"{row['article']}_{suffix}" if suffix else str(row["article"])
        units: dict[str, str] | None = None
        src = source_map.get((lid, ed))
        if src is not None:
            if (lid, ed) not in parsed_cache:
                parsed_cache[(lid, ed)] = _complete_source_articles(src, root)
            if isinstance(row.get("article"), int):
                units = independently_pinned_units(src, row["article"], suffix, parsed_cache[(lid, ed)])
        classified = classify_article_omission(
            row,
            rules_by_law_art.get((lid, art_str), ()),
            units=units,
        )
        counts[classified["bucket"]] += 1
        results.append(classified)

    results.sort(key=lambda r: (r["law"], r["article"]))
    mixed_gaps.sort(key=lambda r: (r["law"], r["article"]))
    return {
        "conclusions_revision": payload.get("revision", ""),
        "pure_blocked_total": len(results),
        "by_bucket": {b: counts.get(b, 0) for b in BUCKETS},
        "mixed_gap_total": len(mixed_gaps),
        "mixed_gap_articles": mixed_gaps,
        "articles": results,
    }


def _statute_n_files(meta: Mapping[str, Any], root: Path) -> tuple[Path, list[Path]]:
    n_mod = meta["module"].replace("CnLawNational.S.", "CnLawNational.N.", 1)
    base = root.joinpath(*n_mod.split("."))
    main_file = base.with_suffix(".lean")
    shard_files = sorted(base.glob("Part*.lean")) if base.is_dir() else []
    return main_file, shard_files


def validate_law_norms(
    law_id: str,
    root: Path = ROOT,
    *,
    source_map: Mapping[tuple[str, str], dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Fail-closed offline validation of one statute's CnLawNational/N items against pinned corpus."""
    catalog = {m["law_id"]: m for m in load_national_index(root)}
    meta = catalog.get(law_id)
    if meta is None:
        raise ValueError(f"Unknown national statute law_id: {law_id!r}")

    src, parsed_articles = load_pinned_law_articles(law_id, root, source_map=source_map)
    art_map = {art_key(a.article_no): a for a in parsed_articles if not getattr(a, "reserved", False)}

    main_file, shard_files = _statute_n_files(meta, root)
    if not main_file.is_file():
        raise ValueError(f"Missing CnLawNational/N module for {law_id}: {main_file}")

    item_files = shard_files if shard_files else [main_file]
    seen_positions: set[tuple[str, int]] = set()
    total_items = 0
    total_norms = 0
    errors: list[str] = []

    for path in item_files:
        rel = path.relative_to(root).as_posix()
        for line_no, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if not line.startswith("def i_"):
                continue
            loc_label = f"{rel}#L{line_no}"
            match = ITEM.fullmatch(line)
            if not match or match[1] != meta["module"]:
                errors.append(f"{loc_label}: malformed Item definition or wrong S module")
                continue
            akey, pno = match[2], int(match[3])
            if (akey, pno) in seen_positions:
                errors.append(f"{loc_label}: duplicate (article, para) position ({akey}, {pno})")
                continue
            seen_positions.add((akey, pno))
            total_items += 1
            try:
                rules = parse_rules(match[4])
            except ValueError as exc:
                errors.append(f"{loc_label}: {exc}")
                continue

            art = art_map.get(akey)
            if art is None:
                errors.append(f"{loc_label}: article {akey!r} absent from pinned corpus")
                continue
            ptext = para_full_text(art, pno)
            if ptext is None:
                errors.append(f"{loc_label}: paragraph {akey}#{pno} absent from pinned corpus")
                continue

            base_str, _, suf_str = akey.partition("_")
            units = (
                independently_pinned_units(src, int(base_str), int(suf_str or "0"), parsed_articles)
                if base_str.isdigit() and (not suf_str or suf_str.isdigit())
                else {}
            )
            unit_offsets, _, _ = compute_unit_layout(units) if units else ({}, {}, set())

            for rank, fields in enumerate(rules, 1):
                total_norms += 1
                raw_rule = {"law_id": law_id, "article": akey, "para": pno, **fields}
                clean, err = validate_norm(raw_rule, law_id, art_map)
                if err or clean is None:
                    errors.append(f"{loc_label} rule {rank}: validate_norm rejected ({err})")
                    continue
                for key, val in fields.items():
                    if clean[key] != val:
                        errors.append(f"{loc_label} rule {rank}: unnormalized field {key!r}")
                if format_norm_expr(fields) != format_norm_expr(clean):
                    errors.append(f"{loc_label} rule {rank}: format_norm_expr drift")
                if norm_ws(fields["quote"]) not in norm_ws(ptext):
                    errors.append(f"{loc_label} rule {rank}: quote not verbatim in paragraph {akey}#{pno}")
                if units and str(pno) in units:
                    located = locate_quote_positions(
                        units,
                        unit_offsets,
                        str(pno),
                        fields["quote"],
                        require_unique=True,
                    )
                    if not located:
                        errors.append(
                            f"{loc_label} rule {rank}: quote is missing or ambiguous in pinned unit {akey}#{pno}"
                        )

    main_text = main_file.read_text(encoding="utf-8")
    item_thm = re.search(r"theorem item_count : items\.length = (\d+)", main_text)
    norm_thm = re.search(r"theorem norm_count : normCount items = (\d+)", main_text)
    if not item_thm or int(item_thm.group(1)) != total_items:
        declared_items = item_thm.group(1) if item_thm else "missing"
        errors.append(
            f"{main_file.relative_to(root).as_posix()}: item_count theorem={declared_items} != parsed={total_items}"
        )
    if not norm_thm or int(norm_thm.group(1)) != total_norms:
        declared_norms = norm_thm.group(1) if norm_thm else "missing"
        errors.append(
            f"{main_file.relative_to(root).as_posix()}: norm_count theorem={declared_norms} != parsed={total_norms}"
        )

    return {
        "law_id": law_id,
        "edition": src.get("edition", ""),
        "items": total_items,
        "norms": total_norms,
        "ok": not errors,
        "errors": errors,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--laws",
        nargs="*",
        default=None,
        help="Optional law_id filter (e.g. cn_01_001 cn_02_011 cn_02_015)",
    )
    parser.add_argument(
        "--conclusions",
        type=Path,
        default=None,
        help="Override path to norm_verify_article_conclusions.json",
    )
    parser.add_argument(
        "--validate",
        action="store_true",
        help="Validate CnLawNational/N items & verbatim quotes against pinned corpus for --laws",
    )
    parser.add_argument(
        "--summary-only",
        action="store_true",
        help="Omit per-article details when printing the classification report",
    )
    args = parser.parse_args(argv)

    law_filter = set(args.laws) if args.laws else None
    try:
        report = audit_repository_omissions(
            ROOT,
            conclusions_path=args.conclusions,
            law_filter=law_filter,
        )
        targets = (
            sorted(law_filter)
            if law_filter
            else sorted({a["law"] for a in report.get("articles", ())})
        )
        failed: list[dict[str, Any]] = []
        if args.validate:
            source_map = _resolve_complete_source_map(ROOT)
            validations = [validate_law_norms(lid, ROOT, source_map=source_map) for lid in targets]
            report["validations"] = validations
            failed = [v for v in validations if not v["ok"]]
        if args.summary_only:
            report = {
                k: v
                for k, v in report.items()
                if k not in ("articles", "mixed_gap_articles")
            }
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 1 if failed else 0
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f"audit_national_norm_omissions: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
