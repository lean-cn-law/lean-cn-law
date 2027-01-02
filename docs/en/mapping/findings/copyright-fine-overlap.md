## Can a copyright fine be below CNY 50,000 at exactly CNY 50,000 in turnover?

Module and namespace `CnLaw.Findings.CopyrightFineOverlap`. The [proofs](../../../../CnLaw/Findings/CopyrightFineOverlap.lean) compare the [original regulation calculations](../../../../CnLaw/Findings/AdminRegsZ3Discoveries.lean) with [practice review entries 56, 57 and 120](../../../../reports/practice-review/verdicts-726/verdicts.jsonl).

Assume an unauthorized online communication of a work to the public in 2024. No exception applies, the conduct harms the public interest and both measures of turnover give CNY 50,000 on the same basis. The comparison covers ordinary ranges if a fine is imposed.

| Proposed fine in CNY | Union of the two literal regulatory ranges | Copyright Law Article 53 |
| --- | --- | --- |
| 49,999.99 | Within the capped range | Below the onefold minimum |
| 50,000 | In both ranges | Exactly the turnover amount |
| 250,000 | In both ranges | Exactly five times turnover |
| 250,000.01 | Above both ranges | Above five times turnover |

The 1 March 2013 revisions of [Articles 18 and 19 of the Regulation on the Protection of the Right of Communication through Information Networks](https://www.cac.gov.cn/2013-02/08/c_126468776.htm) and [Article 36 of the Implementing Regulations of the Copyright Law](https://ipc.court.gov.cn/zh-cn/news/view-6243.html) use two inclusive thresholds in the original model. Zero records the lack of a stated minimum in the capped range. Only positive fines enter the comparison. Discretion to impose a fine, mitigation, warnings and confiscation require separate analysis.

[Article 53 of the Copyright Law](https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html), amended in 2020 and effective 1 June 2021, uses a strict lower bracket. [Item 33 of the amendment decision](https://www.ncac.gov.cn/xxfb/ywxx/202011/t20201112_47358.html) renumbered and revised former Article 48. Implementing Article 36 still cites Article 48. Check the same conduct against the revised list independently. The comparison follows statutory priority under [Legislation Law Article 99](https://www.spp.gov.cn/spp/fl/202303/t20230314_608394.shtml) within the overlap.

| Question | Proofs |
| --- | --- |
| The regulatory conduct, temporal applicability, coverage of the same act by Article 53, public interest harm and a shared turnover measure must all be established. Any negative excludes the comparison. Unresolved facts otherwise keep it pending | `comparison_bounds`, `comparison_pending`, `scope_results` |
| The penalty clauses in Article 18 and Implementing Article 36 expressly mention public interest harm. Article 19 omits it. Even for Article 19(1), check authorization and exceptions under Article 53(6) and public interest harm separately | `separate_public_harm` |
| No turnover, established difficulty of calculation or turnover below CNY 50,000 gives a cap of CNY 250,000. Missing evidence remains pending. Test the threshold and one fen on either side under each provision | `cap_iff`, `multiple_iff`, `one_cent_controls` |
| For every known turnover, the statutory range matches the proposed strict lower bracket on positive amounts and adds no amount | `matches_proposed_range`, `no_new_amount` |
| The sets differ only at turnover of CNY 50,000. The extra positive fines in the literal regulatory reading run from CNY 0.01 to 49,999.99 inclusive | `removed_iff`, `unique_break` |

The [three leads](../../../../data/defect_findings/copyright_fine_overlap.json) retain their original proofs and pending review status. Either instrument may require independent analysis outside the comparison.
