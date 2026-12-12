# Judicial interpretations and national article references

[Review table](../../reports/judicial_links.md) · [Data](../../results/judicial_links/) · [中文](../judicial-links.md) · [24 initial readings](judicial-triage.md) · [Historical numbers](edition-links.md)

## Look up a candidate or statute

Run these commands at the repository root. A candidate query includes the national edition label and both evidence groups with links to the cited files. A statute query accepts a Chinese full title, short title or national ID. It returns only citations in the pinned tree, including records marked repealed.

```sh
python scripts/judicial_links.py --candidate 18e8d539d02d
python scripts/judicial_links.py --law cn_09_003
python scripts/judicial_links.py --check
```

Candidate `18e8d539d02d` concerns Article 201 of the Civil Procedure Law. [Comparing editions](edition-links.md) places the text cited in Article 351 of the interpretation at Article 205 in the newer law. A matching number cannot establish that the interpretation resolves the issue.

## Review order

Each `article_keys` pair records the base article and insertion suffix. Candidate `7787f7ed5987` retains only 37 in its numeric array. Its headline and quote identify Criminal Law Article 37-1, encoded as `[37, 1]` separately from Article 37. The parser follows alternatives as well as lists. A candidate date differing from the national skeleton receives an `edition_mismatch` flag and stays out of the first group.

1. `direct` requires an explicit article match, an active mirror label and an interpretation date at least as recent as the statute edition label. Printed numbers come from the [national skeleton](../../CnLawNational/S/). Inserted articles retain a distinct suffix. Reviewers still need to check paragraphs, actors, conditions, exceptions, temporal scope and interpretive authority.
2. `other` retains older, uncertain, historical, version-qualified and range-derived references. A candidate can have both types of evidence and is then counted in the first group.
3. `no_article_link` records no detected same-article citation. Implicit references, cross-sentence citations, abbreviations, splits, mergers and renumbering may escape detection. All candidates remain open to legal review.

## Reproduce

Two labor dispute interpretations list the full title of the Labor Dispute Mediation and Arbitration Law in their prefaces. They use the shorter “调解仲裁法” before article numbers at 14 locations without an explicit abbreviation declaration. Those locations remain for manual review and are linked to neither that law nor the Arbitration Law.

Supplements one through seven on criminal offence names have columns for Criminal Law articles and offence names. Only a matching document path and both column labels enable reading article numbers from row starts and Markdown headings. Insertions retain their suffixes. Parenthesized amendment numbers are excluded. The 127 recovered positions carry `offence_table` and enter secondary review only. The eighth supplement uses a direct citation in prose.

The full check reads pinned Git objects directly. No checkout is required. Replace `--check` with `--write` to regenerate after changing the generator.

```sh
git clone --no-checkout https://github.com/lexifina/china-law.git /path/to/china-law
python scripts/judicial_links.py --mirror /path/to/china-law --check
python -m unittest discover -s scripts/tests -p test_judicial_links.py
```

- `sources.jsonl` deduplicates by directory path and Git tree. Each changed directory is read after its commit. A removed directory contributes no new text. Repeal notices are counted separately. The event date comes from the mirror's `In-force` field. Corrections at the tip use the latest non-correction label. Conflicting dates trigger review. The cutoff label is 2026-12-12. Check official texts and partial repeals independently.
- `citations.jsonl` covers articles, full texts, prefaces and attachments, excluding README files, tables of contents and ordinary Markdown headings. The offence tables use the separate rule above. The scanner recognizes bracketed names and selected contextual bare names followed by article numbers on the same line. It separates lists and expands unambiguous ranges in skeleton order. Paragraphs and items remain in the quote. Duplicate source, file, line, quote and target combinations count once. `target_exists` checks numbering only. `retired_title` records a mention from the repository's repeal register, including possible transitional or historical usage.
- `candidates.jsonl` covers all [393 retained candidates](../../reports/national_300_semantic_audit/survived_candidates.jsonl). Entries in `direct` and `other` are zero-based citation indices. Each citation's `source` is a zero-based source index. Text line numbers start at one.
- Offline `--check` replays retained quotes, article numbers, candidate groups, hashes and the report. Use `--mirror` to verify completeness and source locations. This index supports candidate review and downstream impact analysis. Authority, formal registration and substantive interpretation require separate checks.
