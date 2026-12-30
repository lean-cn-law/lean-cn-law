"""AI: Attach compiled interpretation evidence to its exact workbench node."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
from source_windows import active_at_start
from review_source_explanations import reuse_fact, render_reuse, LANGUAGES, grammar_review_rows, at_path


def _source_key(location, quote):
    law, _edition, article, paragraph = location.split(":", 3)
    return law, article, paragraph, quote


def _edition_evidence(model, edition):
    """AI: Report what the retained source can show, not a legal answer at a case instant."""
    recorded = [row["window"] for row in model["recordedWindows"]
                if row["edition"] == edition and row["window"] is not None]
    window = recorded[0] if len(recorded) == 1 else None
    required = model.get("requiredWindow")
    if window is None:
        status = "unresolved-edition"
    elif required is not None:
        context_status = active_at_start(required, window)
        status = ("visible" if context_status is True else
                  "outside-required-context" if context_status is False else "unresolved-context")
    else:
        status = "visible"
    return {"definitionSource": model["source"], "selectedEdition": edition,
            "recordedEditionWindow": window, "requiredContextWindow": required,
            "requiredContextSource": model.get("requiredContextSource"),
            "editionStatus": status}


def _node_spans(tree):
    spans = defaultdict(list)

    def visit(node, start):
        # These fields are owned by this projection. A different selected
        # edition or an empty index must not leave previously derived evidence.
        node.pop("interpretationEvidence", None)
        node.pop("interpretationEditionEvidence", None)
        # Remove only our prior output, never an author's later edit.
        grammar = node.pop("generatedGrammarReview", None)
        if isinstance(grammar, dict) and node.get("explanation") == grammar.get("text"):
            if grammar.get("hadExplanation"):
                node["explanation"] = grammar.get("previousExplanation", "")
            else:
                node.pop("explanation", None)
        prior = node.pop("generatedReviewExplanation", None)
        if isinstance(prior, dict) and node.get("explanation") == prior.get("text"):
            if prior.get("hadExplanation"):
                node["explanation"] = prior.get("previousExplanation", "")
            else:
                node.pop("explanation", None)
        end = start
        if "text" in node:
            end += 1
        else:
            for child in node["children"]:
                end = visit(child, end)
        spans[(start, end - start)].append(node)
        return end

    visit(tree, 0)
    return spans


def _tree_text(tree):
    if "text" in tree:
        return tree["text"]
    return "".join(_tree_text(child) for child in tree["children"])


def _attach_reuse(row, spans, reuse_by_source, language):
    source = row["source"]
    key = source.get("articleKey")
    if key is None and source.get("suffix", 0) == 0:
        key = str(source["article"])
    if key is None or not source.get("edition") or _tree_text(row["tree"]) != source["quotation"]:
        return
    location = f"{source['law']}:{source['edition']}:{key}:{source['paragraph']}"
    by_span = defaultdict(list)
    for entry, occurrence, fact in reuse_by_source[(location, source["quotation"])]:
        by_span[(occurrence["firstToken"], occurrence["tokenCount"])].append(fact)
    for span, facts in by_span.items():
        targets = spans.get(span, [])
        if len(targets) != 1 or len(facts) != 1:
            continue
        node, fact = targets[0], facts[0]
        # Author-owned review content always wins. Keep the generated field
        # distinguishable for reprojection, language changes and provenance.
        if any(node.get(field) for field in ("explanation", "description", "review",
                                           "scope", "scopeFacets", "summary", "note")):
            continue
        text = render_reuse(fact, language)
        node["generatedReviewExplanation"] = {
            **fact, "language": language, "text": text, "source": location,
            "firstToken": span[0], "tokenCount": span[1],
            "hadExplanation": "explanation" in node,
            "previousExplanation": node.get("explanation")}
        node["explanation"] = text


def _attach_grammar(row, language):
    generated = defaultdict(list)
    for fact in grammar_review_rows(row, row.get("grammarReview"), language):
        generated[tuple(fact["path"])].append(fact)
    for path, facts in generated.items():
        node = at_path(row["tree"], path)
        text = " ".join(fact["text"] for fact in facts)
        node["generatedGrammarReview"] = {
            "language": language, "facts": facts, "text": text,
            "sourceKey": row["grammarReview"]["sourceKey"],
            "quotation": row["grammarReview"]["quotation"],
            "hadExplanation": "explanation" in node,
            "previousExplanation": node.get("explanation")}
        node["explanation"] = text


def project(workbench, index, review_language=None):
    """AI: Do not match by word spelling, or reuse a prior commit's interpretation."""
    if index["dirty"] or index["commit"] != workbench.get("sourceRef"):
        raise ValueError("workbench and compiled terminology must share a clean commit")

    if review_language is not None and review_language not in LANGUAGES:
        raise ValueError("unsupported review language")
    reuse_by_source = defaultdict(list)
    if review_language is not None:
        for entry in index["entries"]:
            for occurrence in entry.get("occurrences", []):
                fact = reuse_fact(entry, occurrence)
                if fact is None:
                    continue
                # Fixed-source locations are explicit printed occurrences.
                # A retained date alone never proves the exact text or span.
                locations = {occurrence["source"], *occurrence.get("printedSources", [])}
                for location in locations:
                    reuse_by_source[(location, occurrence["quotation"])].append((entry, occurrence, fact))
    models_by_source = defaultdict(list)
    for entry in index["entries"]:
        for model in entry["models"]:
            if model.get("parallelRole") or model.get("node"):
                models_by_source[_source_key(model["source"], model["quotation"])].append(model)

    pairs = defaultdict(list)
    for edge in index["nodeCompetitionProofs"]:
        if edge["fragment"]:
            pairs[edge["node"]].append(edge)

    attached = 0
    for group in workbench["groups"]:
        for row in group.get("syntaxRows", []):
            spans = _node_spans(row["tree"])
            source = row["source"]
            article_key = source.get("articleKey")
            if article_key is None and source.get("suffix", 0) == 0:
                article_key = str(source["article"])
            if article_key is None or source.get("registration") != "registered":
                continue
            if review_language is not None:
                # A selected static bundle resolves its own term occurrences.
                # Do not fall back to a span-only reader when that bundle is stale.
                if row.get("grammarReview") is None:
                    _attach_reuse(row, spans, reuse_by_source, review_language)
                _attach_grammar(row, review_language)
            key = source["law"], article_key, source["paragraph"], source["quotation"]
            if not models_by_source[key]:
                continue
            by_span = defaultdict(list)
            for model in models_by_source[key]:
                by_span[(model["firstToken"], model["tokenCount"])].append(model)
            for span, models in by_span.items():
                targets = spans.get(span, [])
                if len(targets) != 1:
                    # A parent and child may share a span. Never guess a level.
                    continue
                node = targets[0]
                parallel = {}
                competing = {}
                candidate_basis = {}
                matches = defaultdict(set)
                for model in models:
                    name = model["model"]
                    entry = {"id": name, "title": model["proposal"]}
                    role = model.get("parallelRole")
                    basis = _edition_evidence(model, source["edition"])
                    if model.get("node") and not role:
                        # The same short candidate ID can exist at another node.
                        origin = (model["node"], name)
                        candidate_basis[origin] = {"node": origin[0], "id": name, **basis}
                    if basis["editionStatus"] != "visible":
                        continue
                    if role:
                        parallel[name] = {**entry, "role": model["parallelRole"],
                                          "sourceNodes": model["sourceNodes"]}
                    elif model.get("node"):
                        competing[(model["node"], name)] = {**entry, "node": model["node"]}
                        matches[model["node"]].add(name)
                edges = []
                for proof_node, candidate_ids in matches.items():
                    for edge in pairs[proof_node]:
                        if edge["left"] in candidate_ids and edge["right"] in candidate_ids:
                            edges.append({"left": edge["left"], "right": edge["right"],
                                          "proof": {"node": proof_node, "statement": edge["fragment"]},
                                          "leftBasis": candidate_basis[(proof_node, edge["left"])],
                                          "rightBasis": candidate_basis[(proof_node, edge["right"])]})
                if parallel or edges:
                    node["interpretationEvidence"] = {
                        "parallel": list(parallel.values()),
                        "competing": list(competing.values()),
                        "pairs": edges,
                    }
                    attached += 1
                if candidate_basis:
                    # An earlier edition can have a visible candidate without a pair.
                    # Keep provenance independently; this neither highlights the node nor
                    # classifies an out-of-context candidate as false or factually unknown.
                    node["interpretationEditionEvidence"] = list(candidate_basis.values())
    return attached


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workbench", type=Path)
    parser.add_argument("terminology", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--review-language", choices=LANGUAGES,
                        help="language of generated review explanations")
    args = parser.parse_args()
    if args.output.resolve() == args.workbench.resolve():
        parser.error("use a separate output; preserve the original workbench export")
    workbench = json.loads(args.workbench.read_text(encoding="utf-8"))
    index = json.loads(args.terminology.read_text(encoding="utf-8"))
    count = project(workbench, index, args.review_language)
    args.output.write_text(json.dumps(workbench, ensure_ascii=False, separators=(",", ":")) + "\n",
                           encoding="utf-8")
    print(f"Attached interpretation evidence to {count} exact workbench nodes")


if __name__ == "__main__":
    main()
