## Directives, reporting and records in special equipment supervision

Module `CnLaw.Semantics.Social.SpecialEquipment.Supervision`, namespace `CnLaw.Semantics.SpecialEquipment.Supervision`.

The [Special Equipment Safety Law of the People’s Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html) (`cn_06_022`) was adopted and promulgated on 2013-06-29 and took effect on 2014-01-01. The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=24) identifies the 2013 enactment under social law, item 22. The cited passages on the market regulator’s website match the pinned mirror `lexifina/china-law@8cfb75cf/法律/特种设备安全法`.

| Provision | Test and boundary | Theorems |
| --- | --- | --- |
| 62.1 | Discovery of qualifying misconduct or a hazard on duty requires a written directive. Subsequent issuance requires both an emergency and a demand for emergency measures. | `directive_written_test`, `directive_reissue_test` |
| 63.1 | A major violation or serious hazard requires prompt reporting to the superior department. A lesser hazard alone still requires a directive. The superior’s duty to act promptly depends on actual receipt. | `escalation_report_test`, `hazard_directive_escalation` |
| 64.1 | Local regulators cannot require repeat licensing of a producer or repeat inspection of equipment where the corresponding statutory license or passing result was obtained elsewhere. Proof of one leaves the other open. | `repeat_ban_components`, `repeat_ban_locality` |
| 65.3 | Safety inspections require at least 2 safety inspectors and presentation of valid enforcement credentials. With 1 the team falls short. With 2 or 3 the result depends on presentation. Known nonpresentation defeats compliance even with an unknown count. | `inspection_team_threshold`, `inspection_team_neighbors`, `inspection_count_missing` |
| 66.1 | Ordinary filing requires a record of the inspection, findings and response plus signatures of participating inspectors and the responsible representative. Inspectors must record refusal. This does not establish signature. Conflicting reports of signing and refusal at the same instant leave both outputs unresolved. | `filing_without_refusal`, `inspection_refusal_record` |
| 67.1 | The department and its staff must protect trade secrets learned on duty. If the circumstances of acquisition are unknown, trade secret status alone leaves the duty unresolved. | `supervision_secrecy_test` |
| 62–67 | Each rule checks its own actors and setting. Outside or uncertain scope yields an unresolved result. A negative answers only the specific test. | `supervision_scope_guard` |

External findings determine qualifying misconduct under Article 62, severity, record completeness and proper presentation of credentials. Article 63 covers reporting and response on receipt only. Article 66 leaves alternative filing after refusal outside the test. Article 67 covers confidentiality only. Prompt and subsequent action have no assigned day counts here. No defect is claimed. Independent comparison with statutory text and legal review remain pending.
