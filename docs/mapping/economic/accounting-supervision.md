## 会计法会计监督（第26—31条）

《中华人民共和国会计法》 · cn_05_004 · 2024-07-01 施行（2024 第三次修正） · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.Accounting.Supervision` · 命名空间 `CnLaw.Semantics.Economic.Accounting.Supervision`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 26①前 | 单位负责人保证会计机构、会计人员依法履行职责为羁束义务（恒成立）；是否违反由外部核定，未定不编码为违反。 | `guaranteeDuty_always_established`, `guaranteeDuty_unknown_not_violation` |
| 26①后 | 不得授意、指使、强令违法办理会计事项为禁止，以被禁止事实（授意等）成立为触发；事实未定保持未定，主体与会计机构拒绝权相对（术语相对性）。 | `instigationBarred_established_iff`, `instigationBarred_unknown_stays`, `instigationBarred_no_instigation_not_barred` |
| 26② | 会计机构对违法会计事项有权拒绝办理或按职权纠正为裁量授权（非义务），以违法事项事实为触发；未定不编码为排除。 | `refusalCorrectionRight_identity`, `refusalCorrectionRight_unknown_not_excluded` |
| 27 | 账实不符按有权自行处理/无权处理分流为及时处理/立即报告；权限未定保持未定不越级；『及时』『立即』为外部未量化期间不填充。 | `discrepancyHandling_self_handle_established`, `discrepancyHandling_no_authority_established`, `discrepancyHandling_unknown_blocks` |
| 28① | 任何单位和个人有权检举为裁量授权，以违法事实为触发；未定不编码为义务。 | `reportingRight_identity`, `reportingRight_unknown_not_excluded` |
| 28②③ | 收到检举部门按有权处理/无权处理分流为及时处理/及时移送；权限未定保持未定不越级。 | `reportHandling_authorized_established`, `reportHandling_no_authority_established`, `reportHandling_unknown_blocks` |
| 28④ | 为检举人保密（羁束）、不得将姓名材料转给被检举方（禁止，以转交事实成立为触发）；转交事实未定保持未定，不臆断禁止成立。 | `informationDisclosureBarred_established_iff`, `informationDisclosureBarred_unknown_stays` |
| 29① | 如实提供义务以依法须经审计且已受委托两项合取为条件（negated 主导、fail-closed）；镜像引文省略『有关法律、行政法规规定，』前缀，前缀入 externalFacts 不伪造引文。 | `auditProvideDuty_established_iff`, `auditProvideDuty_negated_dominates`, `auditProvideDuty_both_undetermined` |
| 29② | 不得以任何方式要求或示意出具不实/不当审计报告为禁止（以被禁止事实成立为触发）；『任何方式』开放列举不穷尽；事实未定保持未定。 | `falseReportRequestBarred_established_iff`, `falseReportRequestBarred_unknown_stays` |
| 29③ | 财政部门有权监督会计师事务所审计报告的程序和内容为授权（恒成立），与义务/禁止分列。 | `auditSupervisionPower_always_established` |
| 30① | 财政部门对四项情况实施监督为授权（恒成立）；四项属授权范围明列，不编码为对未列事项的禁止；镜像引文止于引导句，四项入结论说明按官方全文核对。 | `fiscalSupervisionScope_always_established` |
| 30②前 | 金融机构查询权以对第（二）项实施监督且发现重大违法嫌疑合取为必要条件（fail-closed）；重大嫌疑开放概念外部核定。 | `financialInquiryPower_established_iff`, `financialInquiryPower_negated_dominates`, `financialInquiryPower_both_undetermined` |
| 30②后 | 有关单位和金融机构应当给予支持为羁束义务，以依法查询为触发；事实未定保持未定不编码为违反；主体与财政查询权相对。 | `inquirySupportDuty_identity`, `inquirySupportDuty_unknown_not_violation` |
| 31① | 财政、审计、税务、金融管理等部门依职责监督检查并出具结论为羁束职责（恒成立）；具体权限以外部法源核定。 | `departmentalInspection_always_established` |
| 31②前 | 各部门应当加强监督检查协作为羁束义务（恒成立）；协作方式程度外部核定。 | `inspectionCooperationDuty_always_established` |
| 31②后 | 结论互认义务以结论已作出且能够满足其他部门需要合取为条件（negated 主导、fail-closed）；未列情形保持未定不编码为义务否定。 | `conclusionReuseDuty_established_iff`, `conclusionReuseDuty_negated_dominates`, `conclusionReuseDuty_both_undetermined` |

所引原文逐字核对财政部会计司官方全文（kjs.mof.gov.cn，2024 修正版）与全国人大法律法规库 PDF（wb.flk.npc.gov.cn）第三章第26—31条，并与仓库固定镜像逐条规范层（CnLawNational.N.Economic.S004，施行日 2024-07-01）双向一致。版本条号陷阱已排除：2017 旧版保证/拒绝为第28条、检举为第30条，2024 修正后前移为第26/28条，本专题一律采用 2024 版条号。法大大睿契 MCP 本轮未检出工具（连续不可用），已改用官方全文+仓库镜像，未使用任何案号识别工具。引文截断披露：第29条第1款引文省略『有关法律、行政法规规定，』前缀、第30条第1款引文止于引导句『实施监督：』，相关列举/前缀记于 scopeNote 与 externalFacts 并按官方全文核对，不伪造引文字句。事实未定时按强克莱尼三值语义传播，范围外返回未定而非义务否定；裁量授权（可以）、羁束义务（应当）、禁止（不得）分列，必要条件一律 fail-closed；同名术语按主体限定作用域不共享全局谓词。待外部核定：授意指使事实、违法事项、权限状态、检举与转交事实、审计委托、重大违法嫌疑、结论满足需要等。与会计法已登记第36条及在审 PR #2284 条款区间不重叠。
