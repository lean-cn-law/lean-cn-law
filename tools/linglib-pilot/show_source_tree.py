"""Show each compiled syntax node with its slice of the registered quotation."""

import argparse
import json
from pathlib import Path


def source_lines(row):
    quote, nodes = row["quotation"], row["nodes"]
    children = [[] for _ in nodes]
    if not nodes or nodes[0]["parent"] is not None:
        raise ValueError("expected one syntax root")
    for i in range(1, len(nodes)):
        parent = nodes[i]["parent"]
        if type(parent) is not int or not 0 <= parent < i:
            raise ValueError(f"invalid parent for node {i}")
        children[parent].append(i)

    def visit(i, start, depth):
        end = start
        lines = []
        word = nodes[i]["word"]
        if word is not None:
            end += len(word)
            if not word or children[i] or quote[start:end] != word:
                raise ValueError(f"node {i} is not aligned with registered text")
        else:
            for child in children[i]:
                end, descendants = visit(child, end, depth + 1)
                lines.extend(descendants)
            if end == start:
                raise ValueError(f"node {i} has no source text")
        return end, ["  " * depth + "| " + quote[start:end], *lines]

    end, lines = visit(0, 0, 0)
    if end != len(quote):
        raise ValueError("syntax tree does not cover the entire registered quotation")
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiled_json", type=Path)
    args = parser.parse_args()
    rows = json.loads(args.compiled_json.read_text(encoding="utf-8-sig"))
    if not rows:
        parser.error("empty compiled syntax")
    for row in rows:
        registration = row.get("registration")
        if registration == "registered" and row.get("pendingTitle") is None:
            source = "已登记 " + row["law"]
        elif registration == "pending" and row.get("pendingTitle"):
            source = f'待登记 {row["law"]}（{row["pendingTitle"]}）'
        else:
            raise ValueError("source registration is missing or inconsistent")
        print(" / ".join([source, *(row[k] for k in ("edition", "article", "paragraph"))]))
        print(*source_lines(row), "", sep="\n")


if __name__ == "__main__":
    main()
