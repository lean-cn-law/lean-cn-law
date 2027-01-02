## Does an arbitration application on day 11 leave time to submit evidence of an objection?

Module and namespace `CnLaw.Findings.NationalAudit.ObjectionRegistration`. A [reviewer](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-8034271279) noted that the implementing rule already lists proof of an arbitration application. The [comparison](../../../../CnLaw/Findings/NationalAudit/ObjectionRegistration.lean) separates filing suit, commencing either procedure and presenting evidence to the registry.

### What changes if the evidence arrives a day later?

Set registration at day 0. The objector has filed no suit. The institution receives a qualifying arbitration application on day 11. Assume an acceptance notice is the only evidence, delivered and presented to the registry on issue. Neither period shifts and presentation occurs before close of business.

| Record | Suit in time | Suit or arbitration in time | Sufficient evidence submitted in time |
| --- | --- | --- | --- |
| Four days to issue, presented on day 15 | No | Yes | Yes |
| Five days to issue, presented on day 16, complete record | No | Yes | No |
| Same late notice, earlier submissions still unverified | No | Yes | Open |
| Same late notice, other sufficient evidence presented on day 14 | No | Yes | Yes |
| Receipt on day 10 instead, five days to issue and one more day to present | No | Yes | No |

For the notice alone, let `r` be the day the institution receives the application and `l` the time from issue to presentation. All waits of zero to five days meet the day 15 deadline exactly when `r + l ≤ 10`. The wait can change the answer when `10 < r + l ≤ 15`. Day 10 is a planning threshold under these assumptions. The statutory periods remain unchanged.

### What each source addresses

- The [Civil Code](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html), effective 1 January 2021, mentions filing suit in Article 220(2). Article 233 lists arbitration among ways to resolve property disputes. Articles 201 and 203 govern counting and the last day. The first column tests the wording of Article 220, and the second reproduces a [proposed change](../../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean). The columns alone do not decide the validity of registration.
- [Article 83(2) of the implementing rules](https://bdcdj.fuzhou.gov.cn/zwgk/fgwj/202406/t20240618_4844825.htm), as amended in 2024, lists acceptance notices from courts and arbitration commissions among possible documents and addresses failure to submit on time. The third column tests timing and sufficiency. [Guangzhou's guide](https://ghzyj.gz.gov.cn/newyhyshj/bszd/bdcdj/bszn/content/post_9499015.html) illustrates local document requirements. Other jurisdictions need separate checks.
- [Arbitration Law](https://legalinfo.moj.gov.cn/pub/sfbzhfx/zt/2025nzt0120/xcgvxxddzcf/202509/t20250915_525094.html), revised in 2025, effective 1 March 2026. Article 5 distinguishes filing from court acceptance and preserves exceptions for invalid agreements and other statutory rules. Article 35 allows five days from receipt to process the application. Actual delivery, sufficiency and presentation dates are independent inputs. This comparison concerns institutional arbitration under the revised law.
- Supply the verified start and final days. On the registration day only subsequent acts count. Check business hours, extensions and calendar conversions first. The relationship between the Code and the implementing rules, and what counts as filing, remain open for legal review. [Title and good-faith acquisition after expiry](../../../../CnLaw/Semantics/CivilCommercial/Property/ObjectionRemedies.lean) remain separate.

### Proof index

| Input and finding | Proofs |
| --- | --- |
| The suit test agrees with the [existing model](../../../../CnLaw/Semantics/CivilCommercial/Property/RegistryProtectionBonaFide.lean) after an unextended period. Court admissibility is separate from actual filing | `timely_iff`, `existing_court_test`, `acceptance_is_separate` |
| When adding arbitration changes the screen and when timely commencement lacks timely evidence | `old_screen`, `proposed_iff`, `filing_without_materials_iff` |
| One timely sufficient submission suffices. A negative result requires a complete record excluding all submissions. Unresolved evidence remains open | `evidence_iff`, `no_evidence_iff`, `pending_evidence_iff` |
| Recheck inconsistent dates or a claimed sufficient document predating the known filing. A prior suit and later presentation are distinct | `recheck_iff`, `prior_filing`, `incomplete_or_alternative` |
| Waiting time, delivery lag and opposing examples for filing and presentation | `notice_margin_iff`, `wait_matters_iff`, `notice_test_iff`, `guaranteed_result_iff`, `day_eleven`, `either_direction` |

The [proof links](../../../../data/defect_findings/objection_registration.json) leave the review status of `7530a1da3564` unchanged.
