## 建筑法从业资质与发包承包规则（第12—22条）

《中华人民共和国建筑法》 · cn_05_029 · 2019-04-23 第二次修正施行 · 核对 2026-12-19

模块 `CnLaw.Semantics.Economic.Construction.QualificationAndContracting` · 命名空间 `CnLaw.Semantics.Economic.Construction.QualificationAndContracting`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 12 | 从业单位须同时具备注册资本、专业技术人员、技术装备与法律行政法规规定的其他条件（四项合取，negated 主导）；第四项『其他条件』为开放授权，外部核定不臆断封闭清单。 | `qualificationConditions_established_iff`, `qualificationConditions_negated_dominates` |
| 13 | 资质审查合格且取得资质证书方可从业（合取 fail-closed，未取得保持未定不编码禁止）；在资质等级许可范围内活动为必要条件、术语相对性限于单位资质。 | `certificationRequired_established_iff`, `certificationRequired_no_cert_no_permission`, `qualificationScopeCompliance_identity`, `qualificationScopeCompliance_outside_undetermined` |
| 14 | 专业技术人员须取得执业资格证书并在许可范围内活动（合取）；主体与第13条单位资质相对性分列。 | `professionalCertRequired_established_iff`, `professionalCertRequired_negated_dominates` |
| 15 | 依法订立书面合同并明确权利义务（合取）；全面履行合同义务（恒等传播）；违约责任以存在有效合同且未按约定履行为触发（合取 fail-closed）。 | `writtenContractRequired_established_iff`, `fullPerformanceDuty_identity`, `breachLiability_established_iff`, `breachLiability_no_breach_no_liability` |
| 16 | 招投标遵循公开、公正、平等竞争、择优（四项合取，目的解释，择优为裁量）；本法未规定的适用招投标法为开放转致，恒未定不臆断。 | `tenderPrinciples_established_iff`, `tenderPrinciples_negated_dominates`, `applyTenderLawGap_always_undetermined` |
| 17 | 发包方不得受贿回扣索取好处（禁止取反，恒等映射不倒置）；承包方不得行贿提供回扣等不正当手段承揽（禁止取反）；两款主体相对性分列。 | `noBribeAcceptance_established_iff`, `noBribeAcceptance_bribe_prohibited`, `noImproperMeans_established_iff`, `noImproperMeans_means_prohibited` |
| 18 | 造价按国家规定且在合同中约定（合取）；公开招标造价约定须遵守招投标法（必要前提 fail-closed）；按合同约定及时拨付工程款（合取 fail-closed）。 | `contractPriceAgreement_established_iff`, `contractPriceAgreement_negated_dominates`, `openTenderCostLaw_established_iff`, `openTenderCostLaw_no_open_no_gate`, `timelyPaymentDuty_established_iff`, `timelyPaymentDuty_no_contract_no_duty` |
| 19 | 依法招标发包与不适于招标直接发包两条择一（or 主导，两者未定保持未定）；『可以直接发包』为裁量授权恒等传播，不编码为义务或禁止招标。 | `tenderOrDirect_established_iff`, `tenderOrDirect_established_dominates`, `tenderOrDirect_both_undetermined`, `directAwardDiscretion_identity`, `directAwardDiscretion_outside_undetermined` |
| 20 | 公开招标为发布招标公告的必要前提（fail-closed）；招标文件四项载明内容合取、末尾『等』开放列举；开标时间地点公开三项合取；评标依标准程序、投标人具备资质、择优四项合取。 | `tenderAnnouncement_established_iff`, `tenderAnnouncement_no_open_no_announcement`, `tenderDocumentContent_established_iff`, `tenderDocumentContent_negated_dominates`, `bidOpeningProcedure_established_iff`, `bidOpeningProcedure_negated_dominates`, `bidEvaluationSelection_established_iff`, `bidEvaluationSelection_negated_dominates` |
| 21 | 开标评标定标由建设单位依法组织实施（职权，与监督义务分列）；接受行政主管部门监督为独立义务（恒等传播）。 | `tenderOrganization_established_iff`, `supervisionAcceptanceDuty_identity` |
| 22 | 招标发包给依法中标单位、直接发包给具备资质单位各以发包方式为必要前提（合取 fail-closed）；两种方式择一（or 主导，均未定保持未定）。 | `awardToSuccessfulBidder_established_iff`, `awardToSuccessfulBidder_no_tender_no_award`, `directAwardToQualified_established_iff`, `directAwardToQualified_no_direct_no_qualified`, `awardModeChoice_established_iff`, `awardModeChoice_established_dominates`, `awardModeChoice_both_undetermined` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S029，现行版施行日 2019-04-23，全法85条，125款规范节点经 Fail-Closed 逐款原文引证校验）。1997-11-01 通过，2011、2019 两次修正，现行版为 2019-04-23 第二次修正并施行本。信源状态：gov.cn 旧公报页跳首页、国家法律法规数据库动态页无正文、中国人大网旧正文页不可得，在线官方链接本轮不可得，按既定策略回退固定镜像逐字语料为基准；法大大睿契 MCP 法律检索工具本轮未检出，连续多日不可用，改用官方镜像；未用案号识别工具。版本/区间边界：已登记第7—11、24—29、34、35、45、54—63、75条，在审#2862覆盖第64—74、76—80条处罚章、#2904覆盖第54—63条质量管理责任，本专题第12—22条均不重叠不重证。反隐藏冲突：第12条第四项『其他条件』与第20条『等』为开放列举、第16条转致条款外部核定、第12/20条开放列举项外保持未定不臆断；第19条『可以』为裁量授权不编码为义务；禁止规范恒等映射不倒置；资质/执业资格/中标资格外部核定；第13/14条单位资质与执业资格、第17条发文包方与承包方、第21条职权与监督义务均术语相对性分列。三值语义复用 Organization.FactStatus 强克莱尼（negated 主导 and、established 主导 or、not 保持未定），范围外返回未定而非义务否定；必要条件一律 fail-closed。
