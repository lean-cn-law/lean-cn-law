## 关税减免、保税与暂时进出境，哪些事实决定免征、补税与缴纳？

模块 CnLaw.Semantics.Economic.CustomsDuty.ExemptionsAndTemporaryAdmission，命名空间 CnLaw.Semantics.CustomsDuty.ExemptionsAndTemporaryAdmission

《中华人民共和国关税法》（cn_05_066），2024年4月26日第十四届全国人大常委会第九次会议通过，2024年12月1日施行，共72条。本专题覆盖第31条至第43条，与财政部公布的官方法条全文、仓库固定镜像 CnLawNational.N.Economic.S066（i_63—i_86 对应 s_31—s_43）及逐条语料双向核对。第41条第2款倡导性规定、授权转致条款与数额计算不单独立模型，含义在相应范围说明中限定。

| 条文 | 核查方法与关键边界 | 证明 |
| --- | --- | --- |
| 第31条 | 依申请或依职权择一为裁量授权；计税价格、商品归类、原产地三类对象按术语相对性分列；化验检验以「必要时」为必要条，认定结果作为依据另列分量。 | `art31_authority_established_iff`、`art31_authority_negated_iff`、`art31_authority_states`、`art31_authority_provision_article`、`art31_objects_states`、`art31_objects_components_distinct`、`art31_objects_provision_article`、`art31_lab_testing_states`、`art31_lab_testing_components_distinct`、`art31_lab_testing_provision_article` |
| 第32条 | 七项免征情形择一 or 主导，含条约协定免征与「其他」法定兜底；镜像仅存引导句，列举项按官方全文核对并由外部核定，不收窄为封闭必选合取。 | `art32_exemption_states`、`art32_exemption_provision_article` |
| 第33条 | 三项减征情形择一 or 主导并保留第（三）项兜底；前款第一项按海关认定的受损程度办理须两项事实合取。 | `art33_reduction_established_iff`、`art33_reduction_negated_iff`、`art33_reduction_states`、`art33_reduction_provision_article`、`art33_damage_degree_established_iff`、`art33_damage_degree_negated_iff`、`art33_damage_degree_states`、`art33_damage_degree_provision_article` |
| 第34条 | 国务院「可以制定」专项优惠政策为裁量授权，「报全国人大常委会备案」为羁束程序，两分量分列且逐分量锁死。 | `art34_special_policy_states`、`art34_special_policy_components_distinct`、`art34_special_policy_provision_article` |
| 第35条 | 减免税货物依法办理手续、接受监管、监管年限内处置且按国家规定需要补税，补缴关税以必要条失败关闭；第2款进境物品参照执行属转致不臆造。 | `art35_supervision_states`、`art35_supervision_components_distinct`、`art35_supervision_provision_article` |
| 第36条 | 不复运出境转为内销触发征收关税；加工贸易料件或制成品内销另须缓税利息，第二分量以附加事实为必要条；复运出境免征为另一分支，范围外保持未定。 | `art36_bonded_states`、`art36_bonded_components_distinct`、`art36_bonded_provision_article` |
| 第37条 | 「可以暂不缴纳」为裁量授权与「应当六个月内复运」羁束义务分列；九项列举含「其他用于非商业目的」兜底；逾期未复运的缴纳义务两项合取。六个月为公历月期间，由外部事实核定，不硬编码天数。 | `art37_temporary_states`、`art37_temporary_components_distinct`、`art37_temporary_provision_article`、`art37_overdue_established_iff`、`art37_overdue_negated_iff`、`art37_overdue_states`、`art37_overdue_provision_article` |
| 第38条 | 第37条以外的其他暂时进境货物未复运出境须补足关税，其他暂时出境货物未复运进境须缴纳关税，两款分列；比例计算与数额由外部核定，不臆造整数除法截断。 | `art38_other_temporary_established_iff`、`art38_other_temporary_negated_iff`、`art38_other_temporary_states`、`art38_other_temporary_provision_article`、`art38_other_exit_established_iff`、`art38_other_exit_negated_iff`、`art38_other_exit_states`、`art38_other_exit_provision_article` |
| 第39条 | 品质规格原因或不可抗力择一，再与「一年期间内且原状」合取失败关闭；经海关批准为延长期限的许可必要条，海关总署具体办法属授权转致。一年为公历年期间，由外部事实核定。 | `art39_reimport_established_iff`、`art39_reimport_states`、`art39_reimport_provision_article`、`art39_extension_established_iff`、`art39_extension_negated_iff`、`art39_extension_states`、`art39_extension_provision_article` |
| 第40条 | 免费补偿或更换相同货物的不征收关税与「原货物不退运」时重新征收关税两分量分列；申报窗口以合同请求赔偿期限、三年上限与申报事实三项合取。 | `art40_free_replacement_states`、`art40_free_replacement_components_distinct`、`art40_free_replacement_provision_article`、`art40_claim_window_established_iff`、`art40_claim_window_negated_iff`、`art40_claim_window_states`、`art40_claim_window_provision_article` |
| 第41条 | 「可以实施」货物放行与税额确定相分离为裁量授权而非羁束义务；第2款适应新业态与提升信息化水平属倡导性规定，不立语义模型。 | `art41_separation_established_iff`、`art41_separation_negated_iff`、`art41_separation_states`、`art41_separation_provision_article` |
| 第42条 | 「可以按照规定选择海关」为裁量授权；如实申报税额并提供相关资料为羁束义务，必要时补充申报为另一裁量门控，两分量分列不互推。 | `art42_choice_established_iff`、`art42_choice_negated_iff`、`art42_choice_states`、`art42_choice_provision_article`、`art42_declaration_states`、`art42_declaration_components_distinct`、`art42_declaration_provision_article` |
| 第43条 | 十五日内缴纳为羁束义务、次月第五个工作日汇总缴纳为裁量授权，两分量分列；延期缴纳裁量授权以六个月上限为必要条；滞纳金与担保放行各以法定必要条合取触发。上限与期间由外部事实核定，不硬编码天数。 | `art43_deadline_and_consolidation_states`、`art43_deadline_and_consolidation_components_distinct`、`art43_deadline_and_consolidation_provision_article`、`art43_deferral_states`、`art43_deferral_components_distinct`、`art43_deferral_provision_article`、`art43_late_fee_established_iff`、`art43_late_fee_negated_iff`、`art43_late_fee_states`、`art43_late_fee_provision_article`、`art43_guarantee_release_established_iff`、`art43_guarantee_release_negated_iff`、`art43_guarantee_release_states`、`art43_guarantee_release_provision_article` |

三值状态复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼语义：合取由 negated 主导，析取由 established 主导。每次只核所问条款与要件，未核实事实保持 undetermined；「可以」裁量授权与「应当」羁束义务分列；许可、审批、认定与期间事实作必要条失败关闭；开放列举与兜底由外部事实核定，不臆断穷尽。第32条七项、第33条三项与第37条九项列举按官方逐条全文核对，镜像仅存引导句记录处已披露。公历月、年期间是否在期间内由外部事实核定，本模块不硬编码 180/365/1095 天等天数近似；比例、滞纳金数额与延期幅度由外部核定，不臆造整数除法截断。

适用边界：税率与原产地规则（第9—23条）、计税价格确定（第24—30条）、税额确认与追征（第44—49条）、强制执行与退税（第50—53条）、反规避与税款优先（第54—61条）、法律责任与争议解决（第62—66条）不在本专题内，须另查对应条款与现行配套规范。本专题不作立法技术瑕疵、解释空白或有意留白的定性。
