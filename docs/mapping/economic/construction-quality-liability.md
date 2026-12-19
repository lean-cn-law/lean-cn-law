## 建筑法建筑工程质量管理责任（第54—63条）

《中华人民共和国建筑法》 · cn_05_029 · 2019-04-23 第二次修正施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.Construction.QualityLiability` · 命名空间 `CnLaw.Semantics.Economic.Construction.QualityLiability`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 54（一） | 建设单位不得以任何理由要求降低工程质量（禁止，对降低要求取反）。 | `noLowerQualityRequest_established_iff`, `noLowerQualityRequest_violation_prohibited` |
| 54（二） | 设计施工单位对违法降低要求应当拒绝（羁束义务，以违法要求为必要条件，合取 fail-closed）；与第一款主体相对性分列。 | `refuseLoweringRequest_established_iff`, `refuseLoweringRequest_no_violation_no_duty` |
| 55 | 总包对质量负责（以实行总包为必要）；分包连带责任以已分包且分包工程质量问题合取（fail-closed）；分包单位接受总包义务分列。 | `generalContractorQualityDuty_established_iff`, `generalContractorQualityDuty_no_general_no_duty`, `subcontractorJointLiability_established_iff`, `subcontractorJointLiability_no_subcontract_no_liability`, `subcontractorJointLiability_both_undetermined` |
| 56 | 勘察设计单位质量责任（羁束）；设计文件须符合法律/行政法规/质量安全标准/技术规范/合同约定五项合取（negated 主导）；技术指标标注与质量符合国标分列合取。 | `designQualityDuty_established_iff`, `designQualityDuty_negated_dominates`, `designDocCompliance_established_iff`, `designDocCompliance_negated_dominates`, `materialSpecAndStandard_established_iff`, `materialSpecAndStandard_either_missing` |
| 57 | 设计单位不得指定生产厂、供应商（禁止，对指定取反）。 | `noDesignateSupplier_established_iff`, `noDesignateSupplier_designation_prohibited` |
| 58 | 施工企业质量责任（羁束）；按图按标准施工与不得偷工减料合取；设计修改归原设计单位、不得擅改对偶分列（对擅改取反）。 | `constructionQualityDuty_established_iff`, `buildPerDrawingNoShortcut_established_iff`, `buildPerDrawingNoShortcut_shortcut_negates`, `noUnauthorizedModification_established_iff`, `noUnauthorizedModification_modify_prohibited` |
| 59 | 材料检验须依设计要求/施工技术标准/合同约定三项合取（fail-closed）；不合格不得使用（对使用取反）。 | `materialInspectionRequired_established_iff`, `materialInspectionRequired_negated_dominates`, `unqualifiedNotUsed_established_iff`, `unqualifiedNotUsed_use_prohibited` |
| 60 | 合理使用寿命内确保地基基础与主体结构质量（开放概念，年限外部核定，恒等传播）；竣工不得渗漏开裂（取反）；缺陷应修复（羁束合取）。 | `reasonableLifeQuality_identity`, `reasonableLifeQuality_outside_scope_undetermined`, `noLeakageAtCompletion_established_iff`, `noLeakageAtCompletion_defect_prohibited`, `defectRepairDuty_established_iff`, `defectRepairDuty_no_defect_no_duty` |
| 61 | 竣工验收须符合质量标准/完整资料/已签署保修书/其他法定条件四项合取（fail-closed）；未经验收或验收不合格不得交付（析取触发禁止，established 主导，两项未定保持未定）。 | `acceptanceConditions_established_iff`, `acceptanceConditions_negated_dominates`, `noDeliveryWithoutAcceptance_established_iff`, `noDeliveryWithoutAcceptance_either_trigger_blocks`, `noDeliveryWithoutAcceptance_both_undetermined` |
| 62 | 保修范围为开放列举（析取主导，列举项外未定非禁止）；具体范围和最低期限由国务院规定（外部授权，恒未定，不臆断期限）。 | `warrantyScopeCoverage_established_iff`, `warrantyScopeCoverage_established_dominates`, `warrantyScopeCoverage_all_undetermined`, `warrantyTermByCouncil_always_undetermined` |
| 63 | 对质量事故或质量缺陷有权检举控告投诉（析取触发的监督性权利，established 主导，不编码为义务）。 | `qualityIncidentReportRight_established_iff`, `qualityIncidentReportRight_established_dominates`, `qualityIncidentReportRight_both_negated_no_right` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S029，现行版施行日 2019-04-23，全法85条，125 款规范节点经 Fail-Closed 逐款原文引证校验）。1997-11-01 通过，2011、2019 两次修正，现行版为 2019-04-23 第二次修正并施行本。信源状态：gov.cn 旧公报页跳首页、国家法律法规数据库动态页无正文、住建部旧页 404，在线官方链接本轮不可得，按既定策略回退固定镜像逐字语料为基准；法大大睿契 MCP 工具未检出，连续多日不可用，改用官方镜像；未用案号识别工具。版本/区间边界：在审 #2862 覆盖第64—80条处罚章，本专题第54—63条质量管理责任不重叠；既有登记第7—11、24—29、34、35、45、75条不重证。开放概念处理：第60条「合理使用寿命」年限外部核定、第62条保修范围开放列举且具体期限由国务院规定，均保持未定不臆断。三值语义复用 Organization.FactStatus 强克莱尼（negated 主导 and、established 主导 or、not 保持未定），范围外返回未定而非义务否定；裁量/羁束/禁止分列，必要条件一律 fail-closed。
