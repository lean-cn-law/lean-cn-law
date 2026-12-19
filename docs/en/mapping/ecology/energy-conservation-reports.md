---

## Energy Conservation Law · Key energy users and annual reports

The [PRC Energy Conservation Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html) (`cn_07_011`) is used as amended for the second time on 2018-10-26. [Part VII and the closing provision of the amendment decision](https://www.xinhuanet.com/politics/2018-10/27/c_1123620808.htm) took effect on promulgation. Article 87 records 2008-04-01 as the effective date of the earlier revision.
Import the [model](../../../../CnLaw/Semantics/Ecology/EnergyConservation/AnnualReport.lean) as `CnLaw.Semantics.Ecology.EnergyConservation.AnnualReport`. Theorems use the namespace `CnLaw.Semantics.EnergyConservation.AnnualReport`.

| Provision | Test | Public theorems |
| --- | --- | --- |
| Art. 52(2), both items | Annual comprehensive energy consumption of at least 10,000 tonnes of standard coal equivalent qualifies directly. From 5,000 up to but excluding 10,000, designation by either a relevant State Council department or the energy conservation department of a provincial-level government suffices. | `keyUser_iff`, `classification_pending_iff`, `designation_matters_iff`, `equivalent_totals` |
| Art. 53 | After the filing period, check submission to the competent department, coverage of the previous year and other filing requirements. An unverified year differs from a confirmed failure to file. | `filingBreach_iff` |
| Art. 54, first sentence | The department must review a key user's submitted report, even if inaccurate. | `reviewDue_iff`, `missing_vs_false` |
| Art. 82 | Either filing noncompliance or inaccurate contents trigger an order to correct within a set period. An ordinary fine requires failure to correct by the deadline under a valid order. | `correctionDue_iff`, `fine_iff`, `missing_total_blocks_fine`, `wrong_year_and_fine_edges` |

**Synthetic boundaries**　Consumption uses exact nonnegative rational tonnes of standard coal equivalent. At 4,999.999 tonnes even designation is insufficient. At 5,000, two confirmed negatives rule out key-user status, while one unresolved designation and one negative leave it open. At 9,999.999 and 10,000 tonnes the results differ when neither department has designated the user. Missing consumption keeps status unresolved even with both designations confirmed and prevents an affirmative fine finding under Article 82.

Consider a provincially designated user consuming 5,000 tonnes after the 2026 reporting deadline. Assume truthful contents and compliance with all other filing requirements. Coverage of 2025 rules out the correction order, coverage of 2026 triggers it and an unknown year leaves it unresolved. Failure to file and a timely but inaccurate report for the previous year both trigger correction. Only the latter supplies a report for review. An unexpired correction period or timely correction rules out the fine. For overdue non-correction, 1,000,000 to 5,000,000 fen is inclusive. Proposals of 0 (omission), 999,999 and 5,000,001 fen fail.

**Scope**　Cross-checked against Articles 2, 13 and 30 of the [Measures for Energy Conservation Management of Key Energy Users](https://zfxxgk.ndrc.gov.cn/web/iteminfo.jsp?id=18518) (effective 2018-05-01). Consumption by legal entity, accounting year, designation validity, actual submission and agency competence require external findings. `otherFilingRequirements` covers timeliness and completeness of required contents. Accuracy is assessed separately. Specific filing deadlines, conversion factors, corrective measures under the second sentence of Article 54, Article 83 penalties, relief, concurrent sanctions and local rules remain outside scope. Independent Norm comparison is pending.
