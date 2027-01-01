## Environmental Protection Tax Law Art. 9: Ranking by Pollution Equivalent Quantity and Adjustment of Taxed Item Count

[Environmental Protection Tax Law of the PRC, Article 9](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193032/content.html) (`cn_05_049`, as amended on 2025-10-28).

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection` · namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Art. 9(1) | Check the top three air pollutants. Success implies the exact count and membership for every ID. | `art9_paragraph1_iff`, `art9_paragraph1_negated_iff`, `art9_paragraph1_selection`, `art9_paragraph1_edges` |
| Art. 9(2) | Take the top five Class I water pollutants and the top three in the other group. Prove counts and membership separately and reject overlap. | `art9_paragraph2_iff`, `art9_paragraph2_negated_iff`, `art9_paragraph2_selection`, `art9_paragraph2_edges` |
| Art. 9(3) | For a provincial increase at the same outlet, check special emission reduction needs, submission for a decision by the same-level standing committee and filing with both the NPC Standing Committee and the State Council. | `art9_paragraph3_iff`, `art9_paragraph3_negated_iff`, `art9_paragraph3_edges` |

Check each outlet separately. Paragraph 1 also covers air pollutants without an outlet. The first two paragraphs use the ordinary limits. Paragraph 3 checks the conditions and procedure for an increase separately. It does not supply an adjusted local limit.

`RankedGroup.ranked` lists all taxable pollutant IDs in a group. `taxed` lists the IDs actually taxed. IDs identify pollutants and carry no quantity information. External evidence supplies the complete inventory, classification under the annexed table and descending order by pollution equivalent quantity. Water groups share one ID system. Neither list can contain duplicates. The taxed list must stay within the group and have length equal to the smaller of the limit and the group size.

Once the ranking is established, `List.Perm` compares the taxed IDs with the leading IDs, allowing a different enumeration order. A disproved ranking fails. Unresolved ordering, including an unresolved tie, stays pending without a tie-break by ID. An incorrect count, a repeated ID or an out-of-group ID still fails independently of the ranking.

[`data/semantic_coverage/environmental-tax-pollutant-selection.json`](../../../../data/semantic_coverage/environmental-tax-pollutant-selection.json).
