## Special equipment licensing decisions and inspection procedures

Module `CnLaw.Semantics.Social.SpecialEquipment.LicensingInspection`, namespace `CnLaw.Semantics.SpecialEquipment.LicensingInspection`.

The [Special Equipment Safety Law of the PRC](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html) (cn_06_022) was adopted and promulgated on 2013-06-29 and took effect on 2014-01-01. On 2026-12-19 the 6 cited paragraphs in the market regulator’s text matched the pinned mirror `lexifina/china-law@8cfb75cf/法律/特种设备安全法`. A check of the [laws in force](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html) and a search for amendments after 2026-08-28 found no later version.

| Article | Regulator’s duties and limits | Theorems |
| --- | --- | --- |
| 58 | A confirmed failure of any applicable condition, procedure or safety specification bars a grant. Satisfying all three only clears this bar. | `equipment_grant_bar_cases` |
| 59 | For a decision made after acceptance, “within 30 days” includes day 30. Days 29 and 30 qualify, day 31 is late. An unknown count leaves timing open. | `equipment_decision_days`, `equipment_decision_endpoints` |
| 59 | A refusal requires written reasons to the applicant. A confirmed refusal and confirmed omission establish breach. A bar to approval alone cannot establish an actual refusal or the duty to give reasons. | `equipment_refusal_reasons`, `equipment_bar_without_refusal` |
| 60 | Lawful use registration requires both complete records and a query system. Either omission breaches that requirement. Even without registration, reaching the scrapping criteria requires prompt follow-up with the user to ensure lawful scrapping. | `equipment_oversight_triggers` |
| 64 | For a local regulator, match a repeat licensing demand to the producer’s licence obtained elsewhere under this law. Separately match a repeat inspection demand to the equipment’s passing inspection elsewhere under this law. Prior results alone establish no violation. | `equipment_repeat_license`, `equipment_repeat_inspection` |
| 65(3) | At least 2 safety inspectors must participate. With 1 the team falls short. With 2 or 3 the combined result depends on showing valid credentials. Confirmed failure to show them defeats compliance even when the count is unknown. | `equipment_team_count`, `equipment_team_endpoints`, `equipment_team_missing_count` |
| 66 | Each inspection record must cover its content, problems found and action taken. Even a complete record leaves inspectors obliged to document a refusal to sign by the responsible person of the inspected entity. | `equipment_record_and_refusal` |
| 59, 60, 64–66 | If the regulator or matter is outside scope or unconfirmed, the corresponding result stays open. Article 64 checks producer and equipment scope separately. | `equipment_unconfirmed_scope` |

Assess facts for the same matter and mark conflicting evidence as unresolved. The legally counted days are supplied externally after determining the start, exclusions and extensions. Whether a demand repeats an earlier one also requires evidence. A prior pass alone does not settle a new inspection cycle. The model omits procedural disclosure under Article 59, the first two paragraphs of Article 65 and the signature and filing sequence under Article 66. A missing signature alone does not prove refusal. The model does not decide whether noting refusal can replace a signature.
