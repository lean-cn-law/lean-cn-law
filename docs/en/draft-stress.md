# Legislative draft preflight

[中文](../draft-stress.md) · [CLI](../../scripts/draft_stress.py) · [Labor Contract Law replay](../../results/draft_labor/report.md) · [Synthetic schedule](../../results/draft_schedule/report.md)

Run from the repository root. Supply complete UTF-8 texts and the national law title, a JSON schedule pair, or both.

```sh
python -m pip install -r scripts/search-requirements.txt
python scripts/draft_stress.py --title 中华人民共和国劳动合同法 --before corpus/labor_contract_law_2007.md --after corpus/labor_contract_law.md --out results/draft_labor --check --verify-lean
python scripts/draft_stress.py --schedule scripts/tests/fixtures/draft_schedule.json --out results/draft_schedule --check --verify-lean
```

For a new draft drop `--check` and choose a fresh `--out` directory. The command writes or replaces `report.md`, `result.json` and `Replay.lean`. The `--check` flag recomputes and byte-compares all three outputs. The `--verify-lean` flag runs the pinned Lean version and checks each theorem's axiom dependencies. A successful run can still report conflicts. Zero claims means there was no generated arithmetic judgment to check.

## Source coverage and renumbering

The [reverse index summary](../../results/draft_references_summary.json) covers source directories for 300 national laws and 584 administrative regulations. Its 3,137 rows include 885 explicit article numbers, four intervening targets in ranges and 2,248 title-only mentions. The 1,006 rows targeting names outside these 884 sources include historical laws and other bracketed titles. Inspect `target_in_catalog` before counting. The Maritime Traffic Safety Law Article 113 file contains a heading only in the pinned mirror. Its missing body contributes no links. Run `python scripts/draft_references.py --check` to check the recorded digest, source names and scope offline. Rechecking source completeness requires the mirror.

[Historical judicial links](../../scripts/edition_links.py) retain the printed target as `historical_number_only` and add a suggested identical-text match as `historical_text_match` when numbers differ. These rows identify two review locations for one citation. Both preserve `printed_article`, `aligned_article` and `edition_status`. Confirm the applicable edition and context. Laws and administrative regulations still use printed numbers from the fixed snapshot, so historical shifts can be missed.

The report includes title-only mentions in laws, regulations and judicial interpretations when a draft has changes. Judicial `named_only` records carry a null article number and cannot establish coverage of a specific provision. Compound quantities such as one year and six months or one yuan and five jiao are skipped to avoid treating a component as the entire threshold. Review compound amounts, expiry and starting dates separately.

## Text and references

- Use plain text or Markdown. Begin each article with a standalone label such as `第一条之一` or separate its label and body with whitespace. Put chapter headings on their own lines. Supply the proposed consolidated text, keeping the same scope on both sides. Separate titles, preambles, attachments and amending instructions from numbered bodies. Duplicate labels, empty articles or ambiguous initial lines fail.
- Article comparison ignores empty lines and trims each line. The output distinguishes added, missing, edited and marked-deleted articles. Unique identical bodies at different numbers suggest a move. Check splits, mergers, missing material and complex renumbering manually.
- [Law and regulation index](../../scripts/draft_references.py) and [judicial interpretation links](../../scripts/judicial_links.py) provide external references from a fixed snapshot. Rebuild and compare the first index with `python scripts/draft_references.py --mirror /path/to/china-law --check`. The scan also checks explicit single-article references directly after 本法, 本条例, 本办法 and 本规定 in the new draft. Review version, legal effect, numbering and purpose independently. The list separates title-only links. Absence of hits does not establish absence of downstream effects.
- Unique local contexts within an article align comparisons using the same unit. Z3 minimizes the nonnegative integer at which a condition changes. Lean checks the entire half-open difference interval. Adjacent bounds are also tested for integer infeasibility. Money uses fen, durations keep their units and rates use whole basis points (100 basis points per percentage point). An empty integer interval can have fractional solutions.
- The JSON records input hashes and Z3 version. `changes` includes article bodies and line numbers. Comparison offsets `start` and `end` are zero-based Unicode character positions in normalized article text, excluding the end. Check `unpaired` for recognized but unmatched conditions. Compound rules, exceptions, unsupported numerals and unrecognized wording require inspection. The certificate verifies arithmetic on extracted inputs.

**Historical replay.** The [2007 Labor Contract Law](https://jlsi.jl.gov.cn/zcfgjjd/zhl/200805/t20080522_7155100.html), effective 1 January 2008, and its [2012 revision](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html), [effective 1 July 2013](https://www.sz.gov.cn/cn/xxgk/zfxxgj/zcfg/content/post_8965212.html), differ in Articles 57, 63, 66 and 92. The Article 57 capital threshold rose from RMB 500,000 to RMB 2 million. Both endpoints of the Article 92 per-person fine changed. The relevant parties and triggering conditions also require separate review.

## Exact schedules

The [example JSON](../../scripts/tests/fixtures/draft_schedule.json) contains `unit`, `before` and `after`. Each nonempty table consists of tiers with integer `first` (inclusive), integer `stop` (exclusive, `null` for infinity), integer `slope`, integer `offset` and positive integer `divisor`. For nonnegative integer x each tier returns

```text
floor((slope * x + offset) / divisor)
```

Specify the quantity expected to be nondecreasing, e.g. net income. Check the formula and rounding rule independently. The CLI reports gaps and overlaps and suspends evaluation of ambiguous tables. For valid tables it checks every transition, the first internal drop per tier, and the least input with different outputs. The synthetic example removes a compensating offset. When input increases from 9,999 to 10,000 fen, output falls from 9,699 to 9,000 fen.
