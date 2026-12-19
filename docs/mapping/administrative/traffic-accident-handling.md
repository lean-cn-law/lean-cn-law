## 道路交通安全法交通事故处理（第70条至第77条）

《中华人民共和国道路交通安全法》 · cn_04_044 · 2003-10-28 通过，2007、2011、2021 三次修正（2021-04-29 主席令第八十一号）· 2021-04-29 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Administrative.RoadTraffic.AccidentHandling` · 命名空间 `CnLaw.Semantics.Administrative.RoadTraffic.AccidentHandling`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 70(1) | 在道路上发生交通事故，驾驶人应当立即停车、保护现场；造成人身伤亡的，应当立即抢救受伤人员并迅速报告执勤交警或者公安机关交通管理部门；因抢救受伤人员变动现场的，应当标明位置；乘车人、过往车辆驾驶人、过往行人应当协助。均系羁束义务，责任主体分列；不在道路上发生事故时本条不适用，返回未定。 | `accidentImmediateDuties_stop_and_assist`, `accidentImmediateDuties_rescue_iff`, `accidentImmediateDuties_marking_iff`, `accidentImmediateDuties_outside_scope` |
| 70(2) | 未造成人身伤亡且当事人对事实及成因无争议的，可以即行撤离现场、恢复交通、自行协商赔偿（裁量性程序权利资格）；不即行撤离现场的，应当迅速报告执勤交警或者公安机关交通管理部门（羁束义务）。两项资格分列；不在道路上不适用。 | `accidentWithdrawal_withdrawal_iff`, `accidentWithdrawal_stay_report_iff`, `accidentWithdrawal_stay_report_negated`, `accidentWithdrawal_outside_scope` |
| 70(3) | 仅造成轻微财产损失并且基本事实清楚的，当事人应当先撤离现场再协商处理（羁束义务，与第二款的「可以撤离」分列）；轻微财产损失的认定标准条文未规定，为外部事实。 | `minorLossClearance_duty_iff`, `minorLossClearance_outside_scope` |
| 71 | 车辆事故后逃逸的，事故现场目击人员和其他知情人员应当向公安机关交通管理部门或者交通警察举报；举报属实的，该部门应当给予奖励。举报义务与奖励义务分列；未发生逃逸时不适用，返回未定。 | `hitAndRunReporting_report_iff`, `hitAndRunReporting_reward_iff`, `hitAndRunReporting_outside_scope` |
| 72(1) | 公安机关交通管理部门接到交通事故报警后，应当立即派交通警察赶赴现场，先组织抢救受伤人员，并采取措施尽快恢复交通；三项均为羁束义务。 | `policeResponseDuties_on_alarm`, `policeResponseDuties_outside_scope` |
| 72(2) | 交通警察应当对事故现场勘验、检查、收集证据；因收集证据需要，可以扣留事故车辆（裁量授权），但应当妥善保管以备核查（羁束义务）。扣留许可与保管义务分列；非公安机关交通管理部门处理时本条不适用。 | `sceneInvestigation_inspection_duty`, `sceneInvestigation_impound_iff`, `sceneInvestigation_safekeeping_iff`, `sceneInvestigation_outside_scope` |
| 72(3) | 对当事人生理、精神状况等专业性较强的检验，公安机关交通管理部门应当委托专门机构进行鉴定；鉴定结论应当由鉴定人签名。委托义务与签名义务分列；不属于专业性较强的检验不触发，返回未定。 | `specializedAppraisal_entrustment`, `specializedAppraisal_signature_iff` |
| 73 | 公安机关交通管理部门应当根据现场勘验、检查、调查情况和检验、鉴定结论，及时制作交通事故认定书，作为处理交通事故的证据；认定书应当载明基本事实、成因和当事人责任，并送达当事人。制作义务、送达义务与证据属性分列；「及时」的期限与送达方式条文未规定。 | `accidentDeterminationLetter_making_duty`, `accidentDeterminationLetter_service_and_evidence` |
| 74 | 对交通事故损害赔偿的争议，当事人可以请求公安机关交通管理部门调解，也可以直接向人民法院提起民事诉讼（并列路径，不以先调解为前提）；经调解未达成协议或者调解书生效后不履行的，当事人可以向人民法院提起民事诉讼。 | `damageDispute_mediation_and_direct_suit`, `damageDispute_post_mediation_suit_iff`, `damageDispute_outside_scope` |
| 75 | 医疗机构对事故受伤人员应当及时抢救，不得因抢救费用未及时支付而拖延救治；肇事车辆参加强制保险的，由保险公司在责任限额范围内支付抢救费用；抢救费用超过责任限额、未参加强制保险或者肇事后逃逸的，由道路交通事故社会救助基金先行垫付部分或者全部抢救费用，基金管理机构有权向交通事故责任人追偿。追偿权随基金垫付发生；责任限额、费用范围与基金程序依国务院规定，为外部事实。 | `rescueCostFunding_medical_duty`, `rescueCostFunding_insurer_iff`, `rescueCostFunding_fund_advance_iff`, `rescueCostFunding_recovery_tracks_advance`, `rescueCostFunding_outside_scope` |
| 76(1 首句) | 机动车发生交通事故造成人身伤亡、财产损失的，由保险公司在机动车第三者责任强制保险责任限额范围内予以赔偿；该第一层赔偿不以机动车一方有过错为前提。 | `compulsoryInsuranceCompensation_status` |
| 76(1)(一) | 机动车之间发生交通事故的，由有过错的一方承担赔偿责任；双方都有过错的，按照各自过错的比例分担责任。过错认定与比例划分依事实与司法解释，不在本模型内；事故不发生在机动车之间时不适用。 | `motorBetween_fault_party_iff`, `motorBetween_proportional_iff`, `motorBetween_outside_scope` |
| 76(1)(二) | 机动车与非机动车驾驶人、行人之间发生交通事故：非机动车驾驶人、行人没有过错的，由机动车一方承担赔偿责任；有证据证明其有过错的，根据过错程度适当减轻机动车一方责任；机动车一方没有过错的，承担不超过百分之十的赔偿责任。三档责任分列；「适当减轻」幅度与百分之十以内具体比例不在本模型内。 | `motorWeak_full_liability_iff`, `motorWeak_reduced_liability_iff`, `motorWeak_no_fault_cap_iff`, `motorWeak_outside_scope` |
| 76(2) | 交通事故损失由非机动车驾驶人、行人故意碰撞机动车造成的，机动车一方不承担赔偿责任（完全免责）；故意碰撞不成立时免责不适用、责任回归第一款判断，免责被否定不直接推定机动车一方有责。 | `intentionalCollisionExemption_established`, `intentionalCollisionExemption_not_negated` |
| 77 | 车辆在道路以外通行时发生的事故，公安机关交通管理部门接到报案的，参照本法有关规定办理；不属道路以外通行事故或者未接到报案的本条不适用，返回未定。 | `offRoadAccidentReference_follows_report`, `offRoadAccidentReference_outside_scope` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Administrative.S044，施行日期标注 2021-04-29）与上海市人民政府官网现行文本，八条逐字一致；2021-04-29 第三次修正（主席令第八十一号，《关于修改〈中华人民共和国道路交通安全法〉等八部法律的决定》）仅修改第20条第一款驾驶培训备案管理，第70条至第77条自 2007 年第一次修正第76条后未变，全法 8 章 124 条。事实未定时按强克莱尼三值语义传播：未定只在可能影响结果时使结果未定；适用前提不成立的返回未定（本条不适用），不编码为结论否定；「可以」为裁量授权或程序权利资格，「应当」为羁束义务。本专题与已登记的道路通行规则、非机动车借道等章节不重叠。待法学复核：第76条第一款第二项「适当减轻」幅度与「不超过百分之十」的具体裁量、强制保险责任限额与分项限额、第75条社会救助基金垫付范围与追偿程序、第72条扣留事故车辆期限与返还程序、第73条「及时」制作认定书的具体期限。
