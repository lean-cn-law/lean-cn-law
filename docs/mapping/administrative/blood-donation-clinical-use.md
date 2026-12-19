## 《献血法》血站设立、采血规范与临床用血义务

[《中华人民共和国献血法》](https://www.nhc.gov.cn/fzs/c100048/201808/ea9fb73f399d4cedb1b3438825646505.shtml)（1997-12-29 通过并公布，1998-10-01 施行，现行有效，`cn_04_032`）。
[新增语义模块](../../../CnLaw/Semantics/Administrative/BloodDonation/ClinicalUse.lean)覆盖第 8–10、12–16 条；第 11、18 条及第 20 条已由既有模型覆盖，本模块不改动也不重复其买卖禁令与罚款判断。

条文引文取自任务固定的 lexifina/china-law@8cfb75cfc5 第 8–10、12–16 条原文（`OFFICIAL_EXCERPTS.md`），并与国家卫健委公开文本范围对照。事实以三值记录：已证实、已否定、未核定；未核定事实不推定为成立或否定。六个月采集间隔由仓库共享公历日历引擎 `CnLaw.Kernel.TimePeriod` 按六个自然月计算，不折算为固定日数。

| 条款 | 判断范围 | 公开定理 |
| --- | --- | --- |
| 第8条 | 设立血站向公民采集血液须经国务院或省级政府卫生行政部门批准（二者择一）；血站不以营利为目的；应提供安全、卫生、便利条件 | `unapprovedCollection_iff`、`qualifiedApproval_iff`、`forProfitOperation_iff`、`conditionsShortfall_iff` |
| 第9条第1款 | 免费健康检查义务；身体条件不符合献血条件时须说明且不得采集 | `freeCheckBreach_iff`、`unqualifiedCollectionViolation_iff`、`failureToExplain_iff` |
| 第9条第2、3款 | 一般量二百毫升与四百毫升硬上限分开判断；间隔不少于六个自然月；禁止超量、频繁采集 | `volume_boundaries`、`overVolume_iff`、`interval_six_months_boundary`、`prohibitedPattern_iff` |
| 第10条第1款 | 操作规程与制度、采血资格、一次性器材用后销毁 | `operatingRulesBreach_iff`、`staffBreach_iff`、`deviceDisposalBreach_iff` |
| 第10条第2款 | 按国务院卫生行政部门标准保证血液质量 | `qualityBreach_iff` |
| 第10条第3款 | 采集血液须检测；未检测或检测不合格不得向医疗机构提供 | `testingBreach_iff`、`supplyEligible_iff`、`supplyViolation_iff` |
| 第12条 | 临床用血包装、储存、运输均须符合国家卫生标准和要求 | `logisticsCompliant_iff`、`logisticsBreach_iff` |
| 第13条 | 医疗机构核查义务；不得将不符合国家标准血液用于临床 | `verificationBreach_iff`、`nonconformingUse_iff` |
| 第14条第1款 | 只交付采集、储存、分离、检验等费用；具体收费标准由国务院卫生行政部门会同价格主管部门共同制定 | `jointStandardFormulated_iff`、`feeScopeBreach_iff`、`tariffBreach_iff` |
| 第14条第2款 | 无偿献血者本人临床用血免交；配偶和直系亲属依省级政府规定可以免交或减交 | `donorExempt_iff`、`relativeRelation_iff`、`relativeExemptionAuthorized_iff`、`relativeReductionAuthorized_iff`、`relativeReliefAuthorized_iff` |
| 第15条第2款 | 医疗机构为保证应急用血可以临时采集血液，但应依照本法规定确保采血用血安全 | `temporaryCollectionPermitted_iff`、`temporaryCollectionSafety_iff`、`temporaryCollectionViolation_iff` |
| 第16条第1款 | 制定用血计划、遵循合理科学原则、不得浪费和滥用血液 | `planBreach_iff`、`principleBreach_iff`、`wasteOrAbuse_iff` |
| 第16条第2款 | 保留“应当积极推行按血液成份针对医疗实际需要输血”的义务，并记录义务是否履行。已知未履行记为 negated，只表示义务未履行，不是违法或处罚认定。具体管理办法是实施安排，不作为义务是否成立或是否履行的条件。 | `dutyToPromoteActively_iff`、`componentTransfusionObligationPerformed_iff`、`componentTransfusionObligationNotPerformed_iff` |

### 边界与未纳入事项

- 第8条“血站的设立条件和管理办法由国务院卫生行政部门制定”、第9条第1款献血者身体健康条件、第10条第2款质量具体标准、第12–13条国家卫生标准、第14条第1款具体收费标准、第16条第2款具体管理办法均属外部规范，未在本条原文内设定数值或技术指标；收费具体标准与医学判断须外部核对。第16条第2款“应当积极推行”予以保留。义务是否履行按推行与是否针对实际需要的事实记录：已知未履行记为 negated，只表示义务未履行，不是违法成立，也不另造处罚结论。具体管理办法属于实施安排，不作为该义务是否成立或是否履行的条件。
- 第9条第2款“一般为二百毫升”与“最多不得超过四百毫升”分别建模：四百毫升不超硬上限但不等于采用一般量，偏离一般量不自动等同超量；该区分待法学复核确认。
- 第14条第2款“可以按照省、自治区、直辖市人民政府的规定免交或者减交”按裁量性授权建模：配偶和直系亲属身份本身不自动产生减免，省级规定缺失时本条不产生授权；仅规定减交时不自动取得免交授权。“直系亲属”范围按本条外部核定，未与其他法律同名概念合并。
- 第15条第1款国家提倡、指导、动员及第16条第3款国家鼓励新技术研究推广属倡导性条款，未作为独立强制义务建模，不据此主张缺陷。第15条第2款医疗机构临时采集是否还须另行满足第8条血站设立批准，属第8条与第15条的体系衔接问题，留待法学复核；模型未默示扩张或排除。
- “确保献血者的身体健康”作为第10条第1款规范目的表述，未另设为独立于前列要件的条件。

以上为作者形式化初稿，独立 Norm–Semantics 对照与法学复核均尚未完成，不构成法学复核结论或 CI 通过声明。
