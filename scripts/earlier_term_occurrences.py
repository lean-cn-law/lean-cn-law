"""Search registered text before an article; never infer semantic identity."""
from __future__ import annotations

from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re

from parsers import article_sort_key, parse_article_identity

ROOT = Path(__file__).resolve().parents[1]
CONSTITUTION = "cn_01_001"


def address(value: str) -> tuple:
    if not isinstance(value, str) or not re.fullmatch(r"[1-9]\d*(?:[_.]\d+)?", value):
        raise ValueError(f"expected a numbered article key, got {value!r}")
    if "_" in value:
        base, suffix = value.split("_")
        value = f"第{base}条之{suffix}"
    else:
        value = f"第{value}条"
    return article_sort_key(parse_article_identity(value))


def archive(law: str, edition: str):
    if law == CONSTITUTION:
        spec = spec_from_file_location("constitution_history", ROOT / "corpus/constitution-history/reconstruct.py")
        corpus = module_from_spec(spec)
        spec.loader.exec_module(corpus)
        year = int(edition[:4])
        if year not in (1982, 1988, 1993, 1999, 2004, 2018) or int(edition.replace("-", "")) != corpus.EDITION_DATES[year]:
            raise ValueError("specify an exact registered Constitution edition from 1982 onward")
        # Reuse the repository's pinned reconstruction and paragraph boundaries.
        texts = corpus.editions()
        body = texts[year] if year in texts else corpus.source("edition", year)
        for n in corpus.numbered_articles(body):
            paras = corpus.article_paragraphs(body, n)
            if paras is None:
                raise ValueError(f"pinned Constitution archive missing article {n}")
            for p, text in enumerate(paras, 1):
                yield str(n), str(p), text
        return
    records = json.loads((ROOT / "scripts/norm_verify_registrations.json").read_text(encoding="utf-8"))["sources"]
    candidates = [row for row in records if (row["law"], row["edition"]) == (law, edition)
                  and row.get("complete_text")]
    if len(candidates) != 1:
        raise ValueError("no unique complete registered archive for this law and edition")
    from verification.check_semantics_conformance import complete_source_articles
    for article in complete_source_articles(candidates[0]):
        for p in article.paragraphs:
            yield str(article.article_no), str(p.para_no), "\n".join([p.text, *p.items])


def node_spans(row: dict) -> list[tuple]:
    """Use the compiled tree's preorder and exact quotation, not a positional guess."""
    quote, nodes = row["quotation"], row["nodes"]
    if not nodes or nodes[0]["parent"] is not None:
        raise ValueError("compiled syntax must have one root")
    children = [[] for _ in nodes]
    for i, node in enumerate(nodes[1:], 1):
        parent = node["parent"]
        if type(parent) is not int or not 0 <= parent < i:
            raise ValueError("invalid compiled parent")
        children[parent].append(i)
    spans = [None] * len(nodes)
    position = token = expected = 0

    def walk(i):
        nonlocal position, token, expected
        if i != expected:
            raise ValueError("compiled tree is not in preorder")
        expected += 1
        start, first = position, token
        word = nodes[i]["word"]
        if word is not None:
            if not word or children[i] or not quote.startswith(word, position):
                raise ValueError("compiled token does not match quotation")
            position += len(word)
            token += 1
        else:
            for child in children[i]:
                walk(child)
        if position == start:
            raise ValueError("compiled node has no source span")
        spans[i] = (start, position, first, token - first)

    walk(0)
    if position != len(quote):
        raise ValueError("compiled tree does not cover quotation")
    return spans


def search_many(terms, law, edition, before, *, before_paragraph=None,
                page=1, page_size=20, syntax=(), exports=None):
    terms = list(dict.fromkeys(terms))
    if not terms or any(not term.strip() or any(c in term for c in "\r\n\0") for term in terms):
        raise ValueError("provide nonempty single-line source terms")
    if len(terms) > 100 or page < 1 or not 1 <= page_size <= 100:
        raise ValueError("maximum 100 terms; page must be positive and page size 1–100")
    if before_paragraph is not None and before_paragraph < 1:
        raise ValueError("current paragraph must be positive")

    limit = address(before)

    def earlier(article, paragraph):
        order = address(article)
        return order < limit or (order == limit and before_paragraph is not None
                                 and int(paragraph.split(".")[0]) < before_paragraph)

    source = sorted(archive(law, edition), key=lambda row: (address(row[0]), int(row[1])))
    current = [text for article, p, text in source if article == before and
               (before_paragraph is None or p == str(before_paragraph))]
    if not current:
        raise ValueError("current article or paragraph not found in the selected archive")
    prior = {(article, p, quote) for article, p, quote in source if earlier(article, p)}
    compiled = {}
    for row in syntax:
        if (row.get("registration"), row.get("law"), row.get("edition")) != ("registered", law, edition):
            continue
        key = (row["article"], row["paragraph"], row["quotation"])
        if key not in prior:
            continue
        if key in compiled:
            raise ValueError("more than one compiled tree for the same source paragraph")
        compiled[key] = (row, node_spans(row))

    export_lookup = {}
    for entry in exports or ():
        if entry["term"] not in terms:
            continue
        if "printedDefinitions" in entry:
            # With variant syntax the token range and even the surrounding
            # quotation belong to this edition alone. Never borrow a use.
            selected = [row for row in entry["printedDefinitions"]
                        if row["source"].rsplit(":", 3)[:2] == [law, edition]]
            if len(selected) != 1 or entry["source"].rsplit(":", 3)[0] != law:
                continue
            entry = {**selected[0], "term": entry["term"], "id": entry["id"]}
        if entry.get("sourceSegments") or entry["tokenCount"] <= 0:
            continue
        origin = entry["source"].rsplit(":", 3)
        if len(origin) != 4 or origin[0] != law:
            continue
        origin_law, origin_edition, art, para = origin
        if not art or not para:
            continue
        if "printedSources" in entry:
            # A projected definition can move. A use in the requested edition
            # does not establish its defining paragraph.
            locations = [location.rsplit(":", 3) for location in entry["printedSources"]]
            exact = [parts[2:] for parts in locations if len(parts) == 4 and
                     parts[:2] == [origin_law, edition]]
            if len(exact) != 1 or not all(exact[0]):
                continue
            art, para = exact[0]
        retained = [w.get("window") for w in entry.get("recordedWindows", [])
                    if w.get("edition") == edition]
        if origin_edition == edition or (len(retained) == 1 and retained[0] is not None):
            # We still join on the selected edition's exact quotation and token span.
            key = (entry["term"], art, para, entry["quotation"], entry["firstToken"], entry["tokenCount"])
            export_lookup.setdefault(key, []).append(entry["id"])

    # Separate patterns preserve nested matches (地方/地方各级) at the same offset.
    patterns = {term: re.compile(f"(?={re.escape(term)})") for term in terms}
    offset = (page - 1) * page_size
    counts = dict.fromkeys(terms, 0)
    matches = {term: [] for term in terms}
    for article, paragraph, quote in source:
        key = (article, paragraph, quote)
        if key not in prior:
            break
        compiled_row = compiled.get(key)
        for term, pattern in patterns.items():
            for occurrence in pattern.finditer(quote):
                i = counts[term]
                counts[term] += 1
                if not offset <= i < offset + page_size:
                    continue
                start, end = occurrence.start(), occurrence.start() + len(term)
                hit = dict(article=article, paragraph=paragraph, quotation=quote, start=start, end=end,
                           nodes=[], exportStatus="unknown")
                if compiled_row:
                    row, spans = compiled_row
                    for i, (left, right, first, count) in enumerate(spans):
                        if (start, end) == (left, right):
                            bound = export_lookup.get((term, article, paragraph, quote, first, count), [])
                            hit["nodes"].append(dict(sentence=row["key"], ordinal=i,
                                                     category=row["nodes"][i]["syntaxCategory"],
                                                     exports=sorted(set(bound))))
                    if hit["nodes"] and exports is not None:
                        hit["exportStatus"] = ("exported" if any(n["exports"] for n in hit["nodes"])
                                               else "not-in-verified-index")
                matches[term].append(hit)
    return dict(kind="earlier-literal-occurrences", law=law, edition=edition, beforeArticle=before,
                **({ "beforeParagraph": before_paragraph, "currentQuotation": current[0]}
                   if before_paragraph is not None else {}),
                page=page, pageSize=page_size,
                note="Literal matches only; neither equivalence nor a definition is inferred. "
                     "Node references require exact compiled quotations. Offsets are zero-based Unicode characters.",
                queries=[dict(term=t, matchCount=counts[t], matches=matches[t]) for t in terms])


def search(term, law, edition, before, **options):
    result = search_many([term], law, edition, before, **options)
    (query,) = result.pop("queries")
    return {**result, **query}
