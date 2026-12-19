"""AI: Report source reconstruction and independent parse differences, never legal conclusions."""

import argparse
import json
from pathlib import Path


def check(rows, nlp=None):
    identities, seen_parses = set(), {}
    mismatches = 0
    for row in rows:
        identity = tuple(row[k] for k in ("registration", "law", "edition", "article", "paragraph", "key"))
        label = "/".join(identity)
        if identity in identities:
            print(f"REVIEW {label}: duplicate sentence entry")
            mismatches += 1
        identities.add(identity)
        nodes = row["nodes"]
        quote = row["quotation"]
        words = tuple(n["word"] for n in nodes if n["word"] is not None)
        if not words or not all(words) or "".join(words) != quote:
            print(f"REVIEW {label}: syntax leaves do not reconstruct the exact bound quotation")
            mismatches += 1
        if nlp is None or "".join(words) != quote or not words or not all(words):
            continue
        if words not in seen_parses:
            from spacy.tokens import Doc

            authored_cuts = set()
            offset = 0
            for word in words[:-1]:
                offset += len(word)
                authored_cuts.add(offset)
            auto = nlp(quote)
            parser_cuts = {token.idx for token in auto if token.idx}
            fixed = nlp(Doc(nlp.vocab, words=list(words), spaces=[False] * len(words)))
            seen_parses[words] = (authored_cuts ^ parser_cuts, [t.head.i for t in fixed])
        cuts, heads = seen_parses[words]
        if cuts:
            print(f"ADVISORY {label}: independent segmentation differs at {sorted(cuts)}")
        phrase_yield = [[] for _ in nodes]
        leaf = 0
        for idx, node in enumerate(nodes):
            if node["word"] is not None:
                phrase_yield[idx].append(leaf)
                leaf += 1
        for idx in range(len(nodes) - 1, 0, -1):
            parent = nodes[idx]["parent"]
            if isinstance(parent, int) and 0 <= parent < idx:
                phrase_yield[parent].extend(phrase_yield[idx])
        for idx, descendants in enumerate(phrase_yield):
            if nodes[idx]["word"] is not None or len(descendants) < 2:
                continue
            members = set(descendants)
            heads_outside = [i for i in sorted(members) if heads[i] == i or heads[i] not in members]
            if len(heads_outside) > 1:
                print(f"ADVISORY {label}: phrase node {idx} has multiple external dependency heads "
                      f"at leaf indices {heads_outside} (not necessarily a syntax error)")
    print(f"Checked {len(rows)} bound sentences; {mismatches} exact reconstruction/identity finding(s).")
    return mismatches


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("projection", type=Path)
    cli.add_argument("--spacy", action="store_true")
    args = cli.parse_args()
    nlp = None
    if args.spacy:
        import spacy

        nlp = spacy.load("zh_core_web_sm")
    rows = json.loads(args.projection.read_text(encoding="utf-8-sig"))
    if not rows:
        cli.error("compiled export contains no sentence")
    return int(bool(check(rows, nlp)))


if __name__ == "__main__":
    raise SystemExit(main())
