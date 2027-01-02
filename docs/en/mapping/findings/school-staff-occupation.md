## Two school administrators have no express start date. Which case presents a gap?

The module and namespace are `CnLaw.Findings.NationalAudit.SchoolStaffOccupation`. [Criminal law item 2](https://github.com/lean-cn-law/lean-cn-law/issues/448#issuecomment-8034945783) asks when an occupational ban can begin after successful probation. [A supplementary review](https://github.com/lean-cn-law/lean-cn-law/issues/448#issuecomment-7726461476) points to rules specific to school staff. [This comparison](../../../../CnLaw/Findings/NationalAudit/SchoolStaffOccupation.lean) separates the offence before the court, records discovered in recruitment and conduct discovered during employment.

### Which rule applies in court?

Assume a secondary school administrator used the position to commit an offence. The court imposed one year of imprisonment with two years of probation. Probation ended successfully and the original sentence will no longer be executed. The work involves close contact with minors. For the general ban, assume a need to prevent reoffending, a proposed three-year term and no further special restrictions.

| Offence in this case | Article 3(1) of the Opinions | General ban for the same work | Dates under the three readings |
| --- | --- | --- | --- |
| Violent injury | The court must prohibit work involving close contact with minors | Excluded | No general term to calculate |
| Confirmed outside Article 3(1) | The category test fails | Eligible on these facts, with an order at the court’s discretion | No express start. Proposed readings use finality of judgment or expiry of probation |
| Whether the offence is comparable remains open | Unresolved | Unresolved here | No output yet |

The literal function returns `none` in both of the first two cases. Only the second presents a disagreement over the start. Give finality and expiry the external labels 12 and 742. The proposed windows are `(12, 36)` and `(742, 36)`, with the second value in months. The labels distinguish events. Calendar calculation, any further statutory or administrative restrictions and an injunction during probation under Article 72(2) require separate checks.

[The existing Article 37-1 model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SentencingBridgesAndSpecialStatutes.lean) already takes special restrictions into account. This comparison combines that input with the classification of the offence for the same work. The literal window is empty with both proposed windows present exactly when Article 3(1) is ruled out, the general test passes, probation ends successfully and both dates are present. The actual order, the choice of interpretation and other occupations remain open.

### What must the school check as an employer?

Take a different person applying for a job. A secondary school is a [covered employer under Article 130(1)](../../../../CnLaw/Semantics/Social/MinorsProtectionLaw/GeneralProvisions.lean#L561-L598). It must make inquiries with public security organs and procuratorates. Even when all relevant criminal records are ruled out, a record of an administrative violation can matter.

| Record of a violent injury violation, other relevant records ruled out | Duty to inquire | Hiring bar under Article 62, first paragraph |
| --- | --- | --- |
| Found | Yes | Hiring prohibited |
| Unresolved | Yes | Unresolved |
| Ruled out | Yes | This ground does not apply |

The employer must inquire annually during employment. When an inquiry reveals nothing but another source establishes the relevant conduct, the employer must still dismiss the employee promptly. An unverified lead leaves this question open. [The hiring and employment model](../../../../CnLaw/Semantics/Social/MinorsProtection/Safeguards.lean#L251-L307) first checks the type of employer. If coverage is ruled out or unknown, this entry point returns an unresolved status.

### Sources and proof guide

- [Joint Opinions of the Supreme People’s Court, Supreme People’s Procuratorate and the Ministry of Education](https://www.court.gov.cn/zixun/xiangqing/378891.html), [Fa Fa (2022) No. 32](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1779/202211/t20221111_984530.html), issued on 10 November 2022. Articles 1, 3 and 9 cover the general rule, the offence categories and the scope of school staff. The example fixes the role as a school administrator.
- [Law on the Protection of Minors](https://jyt.jiangsu.gov.cn/art/2024/5/13/art_57832_11242137.html), amended on 26 April 2024, Article 62 and Article 130, item 1. Whether conduct outside the four named categories is comparable requires external assessment.
- [Criminal Law](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250311_1958931.html), amended on 29 December 2023, effective on 1 March 2024, Articles 37-1, 72, 76 and 77. [The whole-year model](../../../../CnLaw/Semantics/Criminal/Sentencing/OccupationalBan.lean) checks the three-to-five-year range and agrees with the monthly model for whole years.

| Check | Proofs |
| --- | --- |
| Special rule and incomplete evidence | `special_iff`, `other_crime_iff`, `general_status`, `general_iff`, `incomplete_classification` |
| Exclusion, disagreement, examples and whole years | `special_excludes_all_dates`, `gap_iff`, `no_window_two_reasons`, `years_match_months` |
| Recruitment inquiries and hiring bar | `hiring_evidence`, `hiring_bar_iff`, `either_record_suffices`, `hiring_without_criminal_judgment` |
| Annual inquiry and dismissal | `annual_and_dismissal_iff`, `independent_discovery` |
