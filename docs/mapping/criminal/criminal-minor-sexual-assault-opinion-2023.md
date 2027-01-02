# 《关于办理性侵害未成年人刑事案件的意见》（2023年四部委）形式化映射

- **模块路径**：`CnLaw/Semantics/Criminal/GeneralProvisions/MinorSexualAssaultOpinion2023.lean`
- **命名空间**：`CnLaw.Semantics.Criminal.GeneralProvisions.MinorSexualAssaultOpinion2023`
- **主法源**：《最高人民法院 最高人民检察院 公安部 司法部关于办理性侵害未成年人刑事案件的意见》（2023-05-24 联合印发，2023-06-01 施行，废止 `法发〔2013〕12号`，待登记标识 `fayan_2023_minor_sexual`）
- **关联主法与跨法桥接**：《中华人民共和国刑法》（`cn_08_001`）第 236、236 之一、237、358、359 条（桥接 `PersonalRightsAndSelfDefense.art236AggravationProngs`、`art237ChildMolestationProngs`）；《中华人民共和国未成年人保护法》（桥接 `MinorsProtectionLaw.LegalLiability` 第 117、118、126 条）

## 一、核心规则与定理映射表

| 法条范围 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 第 1–3 条 | `art1CoveredOffenses`、`art1CoveredOffensesMapping`、`art2PrinciplesCompliance`、`art3FemaleStaffParticipation`、`art2_art3_three_valued_spec` | 枚举强奸罪、负有照护职责人员性侵罪等 9 项典型罪名；加害人为未成年人时触发双向保护；女性未成年被害人须有女性工作人员参与/询问 |
| 第 5–7、16 条 | `art5DirectFilingRequired`、`art5ReviewWithinSevenDays`、`art6_7JurisdictionUncertainAction`、`art16PublicDocumentAllowed`、`art5_6_7_16_iff` | 4 项应当直接立案情形及重大疑难复杂案件 7 日审查时限；紧急保护不问管辖、管辖不明先立案再移送；公开诉讼文书严禁披露身份信息及推断资料 |
| 第 17–18 条 | `art17KnowsYoungGirl`、`art18InPublicPresence`、`art17_art18_exact_boundaries` | 不满 12 周岁直接认定明知、已满 12 不满 14 周岁综合外观认定；公共场所有多人在场即满足“当众”，直连刑法第 236/237 条加重项 |
| 第 23、30–31 条 | `art23RepeatQuestioningAllowed`、`art30NonExperientialDetailAdmissible`、`art31TrueWillComprehensiveAssessment`、`art23_30_31_spec` | 一次询问与例外重询双门控；非亲历不可知细节采信；已满 14 周岁未成年被害人真实意志禁止单凭明示反对或同意独立认定 |
| 第 33–35、37–38、40 条 | `art33HivPepTriggered`、`art34GuardianReprimandBridge`、`art35RevocationAndSupport`、`art37_38MinorsLawBridge`、`art40EffectiveEdition` | HIV 阻断治疗；直连未保法第 118 条训诫与家庭教育指导、第 117 条强制报告处分、第 126 条入职查询 5 万元以下强制罚款；2023-06-01 施行并废止旧件 |

## 二、规范边界声明

- 本模块仅刻画 2023 年四部委《意见》公布原文的规则结构与跨法衔接接口，不替代司法机关对“其他证据”“排除合理怀疑”“综合判断”等评价性事实的个案认定。
- 三值强克莱尼判定函数仅在法定要件存在明确否定时返回否定结论；若各要件无明确否定而仍有事实待查，一律保持待查明状态。
