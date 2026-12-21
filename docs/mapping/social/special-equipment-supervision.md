## 特种设备监督检查中的指令、报告与记录

模块 `CnLaw.Semantics.Social.SpecialEquipment.Supervision`，命名空间 `CnLaw.Semantics.SpecialEquipment.Supervision`。

[《中华人民共和国特种设备安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html)（`cn_06_022`）于 2013-06-29 通过并公布，自 2014-01-01 施行。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=24)社会法第 22 项列为 2013 年通过版。市场监管总局所载下列引文与固定镜像 `lexifina/china-law@8cfb75cf/法律/特种设备安全法` 一致。

| 条款 | 判断与边界 | 定理 |
| --- | --- | --- |
| 62.1 | 监管部门依法履职时发现法定违规行为或事故隐患，应发书面指令。紧急情况下还须已要求紧急处置，才触发随后补发。仅情况紧急不够。 | `directive_written_test`, `directive_reissue_test` |
| 63.1 | 发现重大违法或严重隐患，监管部门应及时上报。仅有一般隐患且无重大违法，仍须发书面指令，但不触发本款上报。上级及时处理以实际接报为条件。 | `escalation_report_test`, `hazard_directive_escalation` |
| 64.1 | 地方监管部门不得要求生产单位重复取得异地依法取得的许可，也不得要求重复检验已在异地依法检验合格的设备。两项分别判断。对应结果或异地条件至少一项明确为否，禁令才不成立。两者均未被否定且有一项未明时，该项禁令待核。 | `repeat_ban_components`, `repeat_ban_negated_iff`, `repeat_ban_undetermined_iff`, `repeat_ban_locality` |
| 65.3 | 安全监督检查须有二名以上安全监察人员参加并出示有效执法证件。以上含本数。1 人不足，2、3 人仍看证件。人数未知且确认未出示时，合并条件不满足。 | `inspection_team_threshold`, `inspection_team_neighbors`, `inspection_count_missing` |
| 66.1 | 普通归档前须记录检查内容、问题及处理情况，且参加检查的监察人员与受检单位有关负责人均签字。负责人拒签时监察人员须记载，不能据此推定已经签字。同次签字与拒签均报成立，两项未定。其余情形下，拒签与否不改变普通归档条件，明确无拒签时无需记载拒签，拒签未明时记载义务待核。 | `filing_without_refusal`, `inspection_refusal_record`, `filing_components_of_no_conflict` |
| 67.1 | 监管部门及工作人员对履职中知悉的商业秘密负保密义务。只确认商业秘密属性，知悉场景未知，义务待核。 | `supervision_secrecy_test` |
| 62–67 | 各入口先核本条主体和场景。范围外或未核定均未定，否定仅表示该项条件不满足。 | `supervision_scope_guard` |

违规行为是否符合第62条表述、严重程度、记录完整性和出示证件是否合规均须外部核实。第63条只核上报和接报处理。第66条不判断拒签后能否另行归档。第67条只核保密。未将及时、随后折算成固定天数。未作缺陷定性，逐条原文与规则的独立对照及法学复核待办。
