# Ranking by pollution equivalent quantity and item count adjustment: Environmental Protection Tax Law Art. 9

[中文](../../../topics/economic/environmental-tax-pollutant-selection.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutantSelection.lean) · [Mapping shard](../../mapping/economic/environmental-tax-pollutant-selection.md)

[Environmental Protection Tax Law of the PRC, Article 9](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193032/content.html) (`cn_05_049`, as amended on 2025-10-28).

## Rule and limits

Check each outlet separately. Paragraph 1 also covers air pollutants without an outlet. The first two paragraphs use the ordinary limits. Paragraph 3 checks the conditions and procedure for an increase separately. It does not supply an adjusted local limit.

`RankedGroup.ranked` lists all taxable pollutant IDs in a group. `taxed` lists the IDs actually taxed. IDs identify pollutants and carry no quantity information. External evidence supplies the complete inventory, classification under the annexed table and descending order by pollution equivalent quantity. Water groups share one ID system. Neither list can contain duplicates. The taxed list must stay within the group and have length equal to the smaller of the limit and the group size.

Once the ranking is established, `List.Perm` compares the taxed IDs with the leading IDs, allowing a different enumeration order. A disproved ranking fails. Unresolved ordering, including an unresolved tie, stays pending without a tie-break by ID. An incorrect count, a repeated ID or an out-of-group ID still fails independently of the ranking.

## Examples and boundaries

- Air pollutants A, B, C and D have pollution equivalent quantities of 100, 80, 60 and 40. With this order established, both A, B, C and C, A, B pass. Selecting B, C, D omits A and fails despite the count of three.
- For Class I IDs ranked 1 through 6 and other IDs ranked 11 through 14, tax 1 through 5 and 11 through 13. Changing only one group to 2 through 6 or 12 through 14 fails. An ID shared by the two groups also fails.
- When only two items are available, take both. No increase triggers no further procedure under paragraph 3. An increase with confirmed missing filings fails.

## Verification

`lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`
