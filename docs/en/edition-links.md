# Historical article numbers in judicial interpretations

[中文](../edition-links.md) · [Changes](../../reports/edition_links.md) · [Alignments](../../results/edition_links/alignments.jsonl) · [Citation index](judicial-links.md)

## Why historical text matters

[Article 351 of the 2022 Civil Procedure Interpretation](https://ipc.court.gov.cn/zh-cn/news/view-6228.html) cites Article 201 of the Civil Procedure Law on judicial confirmation of mediation agreements. Compare the [2021 amending decision, item 15](https://nx.jcy.gov.cn/hyxy/ajjj/202112/t20211227_606906.html) with the [2023 amendment](https://ipc.court.gov.cn/zh-cn/news/view-6231.html). The old text matches Article 205. The new Article 201 addresses civil capacity.

The report counts citation locations. A candidate retains a link if it covers both article numbers, loses a number match if it covers only the old one and gains a text match if it covers only the new one. Both the original citation and candidate remain available. The draft tool shows the printed number and suggested text location separately.

## Method

1. Select explicit references in the pinned tree labelled active by the mirror whose event date predates the statute edition. Other trees, title mentions, table entries and inferred range members remain in the citation index. A particular sentence may predate the interpretation’s version label.
2. Use full-text backfills with dated bounds. For pinyin directories before the [layout change](https://github.com/lexifina/china-law/commit/2b03041460d20bbafdfcc1c49c8e31916047fcc1), use the path map and consecutive ordinary `In-force` events. Each interval ends the day before the next event. Require a unique narrowest interval. Git timestamps do not establish commencement. The index records the file at the given commit. Later file-level corrections, transition rules, partial repeals and applicability require review.
3. Preserve article suffixes. Strip the heading and whitespace, retain punctuation and skip deletion markers and texts under eight characters. A unique SHA-256 match in the same statute suggests a location. Report multiple matches, changed text and missing windows separately. Text identity alone cannot resolve the legal question.
4. Each group contains a statute, historical interval and original article number. The `citations` array holds zero-based [citation indices](../../results/judicial_links/citations.jsonl). Retrieve a historical text via `commit:old_path/old_file` and the matching `new_file` via the national skeleton’s path at the pinned commit.

## Reproduce

Use the [full mirror history](judicial-links.md). After changing extraction, regenerate citations first, then edition links and draft results.

```sh
python scripts/judicial_links.py --mirror /path/to/china-law --check
python scripts/edition_links.py --mirror /path/to/china-law --check
python scripts/edition_links.py --check
```

The last command checks internal consistency offline. Substitute `--write` for `--check` in the first two commands to regenerate.
