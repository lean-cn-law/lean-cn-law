"""AI: Attach compiled interpretation evidence to its exact workbench node."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
from source_windows import active_at_start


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


def project(workbench, index):
    """AI: Do not match by word spelling, or reuse a prior commit's interpretation."""
    if index["dirty"] or index["commit"] != workbench.get("sourceRef"):
        raise ValueError("workbench and compiled terminology must share a clean commit")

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
    args = parser.parse_args()
    if args.output.resolve() == args.workbench.resolve():
        parser.error("use a separate output; preserve the original workbench export")
    workbench = json.loads(args.workbench.read_text(encoding="utf-8"))
    index = json.loads(args.terminology.read_text(encoding="utf-8"))
    count = project(workbench, index)
    args.output.write_text(json.dumps(workbench, ensure_ascii=False, separators=(",", ":")) + "\n",
                           encoding="utf-8")
    print(f"Attached interpretation evidence to {count} exact workbench nodes")


if __name__ == "__main__":
    main()
