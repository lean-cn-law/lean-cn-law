---

## 突发事件应对法 · 个人信息销毁与档案归档移交衔接

[《中华人民共和国突发事件应对法》](https://flk.npc.gov.cn/)（2024-06-28 修订，2024-11-01 施行，现行有效，`cn_04_049`；核对日期 2026-12-15）。全国骨架 `CnLawNational.S.Administrative.S049`。关联[行政法法学复核认领 #444](https://github.com/lean-cn-law/lean-cn-law/issues/444)。
新增模块 `CnLaw.Semantics.Administrative.EmergencyResponse.ArchiveHandover`，定理前缀 `CnLaw.Semantics.EmergencyResponse`；不修改既有第7、97条 `FalseInformation` 模块。

| 条款 | 可核验的判断 | 公开定理 |
| --- | --- | --- |
| 第83条 | 机关仅在应对工作需要且履职必需范围内可以要求提供信息；提供义务受法律另有规定限制；获取信息后严格保密并保护通信自由和通信秘密。 | `infoAccessRequest_iff`、`infoAccessSecrecy_iff` |
| 第84条 | 应急处置中有关单位和个人为配合工作或履职需要获取他人个人信息的，应按法定程序和方式取得并确保安全；法定程序、信息安全或非法处理禁止行为任一不满足即进入违反入口。 | `acquisitionDuties_iff` |
| 第85条前句 | 依法履职或履行义务获取的个人信息只能用于突发事件应对，应对结束后应予销毁；目的限制与销毁义务分别核验。 | `personalInfoPurpose_iff`、`personalInfoPurpose_threeState_iff` |
| 第85条后句 | 作为证据使用或者调查评估需要留存或延期销毁的，须同时具备法定需要及合法性、必要性、安全性评估、保护和处理措施、严格依法使用。留存与延期销毁分别作为两条路径，不能互相替代。 | `personalInfoException_iff`、`personalInfoException_threeState_iff`、`personalInfoRetentionTracks_iff`、`personalInfoRetentionTracks_threeState_iff`、`personalInfoBreach_iff`、`personalInfoBreach_threeState_iff` |
| 第86条 | 威胁和危害得到控制或消除后，履行统一领导职责或组织处置的人民政府须宣布解除应急响应、停止相关措施、采取或继续必要措施防止次生衍生或重新引发社会安全事件并组织恢复社会秩序。四项义务逐项给出成立、否定、未定完整三态充要条件。 | `responseEndDuties_iff`、`responseEndDuties_threeState_iff` |
| 第87条 | 应急处置工作结束后，履行统一领导职责的人民政府立即调查评估影响损失、制定恢复重建计划并报告上级；受影响地区人民政府及时组织协调恢复社会秩序和公共设施。 | `reviewDuties_iff` |
| 第92条 | 应对工作结束后，履行统一领导职责的人民政府及时查明经过原因、总结经验教训、制定改进措施并向上级报告。 | `summaryDuties_iff` |
| 第94条前句 | 国家档案主管部门建立档案收集、整理、保护、利用工作机制；该机制义务与形成材料主体的归档移交义务主体分离。四项机制义务逐项给出完整三态充要条件。 | `archiveMechanism_iff`、`archiveMechanism_threeState_iff` |
| 第94条后句 | 应对工作中形成的材料须按国家规定归档并向相关档案馆移交；模型输出归档与移交待完成状态，不等同于逾期或违法；该义务未排除含个人信息材料，也未明示与第85条的衔接。归档、移交及两项待完成状态逐项给出完整三态充要条件。 | `archiveMaterial_iff`、`archiveMaterial_threeState_iff` |
| 第99条 | 违反第84条或第85条个人信息保护规定任一成立且主管部门适格时，进入依法处罚入口。 | `referral_iff` |

**第85、94条衔接场景**：同一份应对中形成且含个人信息的材料，在应对结束且第85条评估例外不合格时，同时触发第85条销毁与第94条归档移交。`handoverStatus_iff` 核验两项触发；`handoverStatus_threeState_iff` 对评估例外、销毁触发、归档触发与字面冲突四项输出逐项给出成立、否定、未定完整三态充要条件；`handoverException_blocks_deletion` 显示第85条评估例外合格时阻断字面立即销毁要求；`handover_literal_unsatisfiable` 证明在严格文义并列下不存在同时销毁原件个人信息并归档原样材料的处理方案。`handover_literal_vs_anonymization`、`handover_literal_vs_specialRule`、`handover_literal_vs_archiveRetention`、`handover_literal_vs_separateTransfer` 在同一合成场景分别展示归档前匿名化/去标识化、特别规定优先、归档属于依法留存例外、个人信息与档案材料分别移交四种候选解释与严格文义相反。

**待法学复核与防误报**：第85、86、94条及第85、94条衔接场景的公开定理除逐分量成立侧外，均同时给出否定与未定三态充要条件（第86条四项义务各自独立对照同一三态前提，第85、94条及衔接场景按输出分量逐一对照），任一输出分量漂移均会使对应三态定理失败。上述并列候选解释全部使用 `Interpretation.Candidate` 并保持 `unverified`，不进入现行规则集（`handover_candidates_unverified`），不得据此认定 `legislativeDefect`；亦不预先定性为 `interpretiveGap` 或 `constructiveLeave`。第85条后句的“调查评估需要”与第94条常规归档的关系、归档前匿名化或去标识化是否足以终止个人信息保护义务、特别规定优先的具体法源均待法学复核。开放概念“必要”“安全风险”“调查评估需要”及机关身份、评估结论、国家规定格式保持外部事实；未建模实际销毁执行、档案利用具体规则、处罚幅度、其他法律竞合及个案裁量。`build_defect_ledger` 扫描本模块无新增缺陷条目。
