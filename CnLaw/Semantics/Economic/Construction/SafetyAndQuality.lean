import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《建筑法》安全生产管理与建筑工程质量专题（第46—62条）

《中华人民共和国建筑法》2019-04-23 第二次修正并施行，全法 85 条。
本模块覆盖第46至62条安全生产与工程质量制度，按既有权威目录
CnLaw/Semantics/Economic/Construction 合批建模。
逐字引文取自仓库固定语料 corpus/national/cn_05_029/articles/。
第48条第二款（鼓励意外伤害保险）与第63条（检举控告投诉权）属倡导性或宣示性条款，不立羁束语义模型。
-/

namespace CnLaw.Semantics.Economic.Construction.SafetyAndQuality
open CnLaw CnLaw.Organization

@[legal_source] def trainingText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 46, "1"⟩
  quotation := "建筑施工企业应当建立健全劳动安全生产教育培训制度，加强对职工安全生产的教育培训；未经安全生产教育培训的人员，不得上岗作业。"

@[legal_source] def violationText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 47, "1"⟩
  quotation := "建筑施工企业和作业人员在施工过程中，应当遵守有关安全生产的法律、法规和建筑行业安全规章、规程，不得违章指挥或者违章作业。作业人员有权对影响人身健康的作业程序和作业条件提出改进意见，有权获得安全生产所需的防护用品。作业人员对危及生命安全和人身健康的行为有权提出批评、检举和控告。"

@[legal_source] def injuryInsuranceText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 48, "1"⟩
  quotation := "建筑施工企业应当依法为职工参加工伤保险缴纳工伤保险费。鼓励企业为从事危险作业的职工办理意外伤害保险，支付保险费。"

@[legal_source] def renovationText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 49, "1"⟩
  quotation := "涉及建筑主体和承重结构变动的装修工程，建设单位应当在施工前委托原设计单位或者具有相应资质条件的设计单位提出设计方案；没有设计方案的，不得施工。"

@[legal_source] def demolitionText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 50, "1"⟩
  quotation := "房屋拆除应当由具备保证安全条件的建筑施工单位承担，由建筑施工单位负责人对安全负责。"

@[legal_source] def accidentText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 51, "1"⟩
  quotation := "施工中发生事故时，建筑施工企业应当采取紧急措施减少人员伤亡和事故损失，并按照国家有关规定及时向有关部门报告。"

@[legal_source] def safetyStandardText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 52, "1"⟩
  quotation := "建筑工程勘察、设计、施工的质量必须符合国家有关建筑工程安全标准的要求，具体管理办法由国务院规定。"

@[legal_source] def certificationText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 53, "1"⟩
  quotation := "国家对从事建筑活动的单位推行质量体系认证制度。从事建筑活动的单位根据自愿原则可以向国务院产品质量监督管理部门或者国务院产品质量监督管理部门授权的部门认可的认证机构申请质量体系认证。经认证合格的，由认证机构颁发质量体系认证证书。"

@[legal_source] def qualityReductionText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 54, "1"⟩
  quotation := "建设单位不得以任何理由，要求建筑设计单位或者建筑施工企业在工程设计或者施工作业中，违反法律、行政法规和建筑工程质量、安全标准，降低工程质量。"

@[legal_source] def jointQualityText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 55, "1"⟩
  quotation := "建筑工程实行总承包的，工程质量由工程总承包单位负责，总承包单位将建筑工程分包给其他单位的，应当对分包工程的质量与分包单位承担连带责任。分包单位应当接受总承包单位的质量管理。"

@[legal_source] def designFileText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 56, "1"⟩
  quotation := "建筑工程的勘察、设计单位必须对其勘察、设计的质量负责。勘察、设计文件应当符合有关法律、行政法规的规定和建筑工程质量、安全标准、建筑工程勘察、设计技术规范以及合同的约定。设计文件选用的建筑材料、建筑构配件和设备，应当注明其规格、型号、性能等技术指标，其质量要求必须符合国家规定的标准。"

@[legal_source] def designerDesignationText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 57, "1"⟩
  quotation := "建筑设计单位对设计文件选用的建筑材料、建筑构配件和设备，不得指定生产厂、供应商。"

@[legal_source] def constructionText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "2"⟩
  quotation := "建筑施工企业必须按照工程设计图纸和施工技术标准施工，不得偷工减料。工程设计的修改由原设计单位负责，建筑施工企业不得擅自修改工程设计。"

@[legal_source] def materialText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 59, "1"⟩
  quotation := "建筑施工企业必须按照工程设计要求、施工技术标准和合同的约定，对建筑材料、建筑构配件和设备进行检验，不合格的不得使用。"

@[legal_source] def defectRepairText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 60, "2"⟩
  quotation := "建筑工程竣工时，屋顶、墙面不得留有渗漏、开裂等质量缺陷；对已发现的质量缺陷，建筑施工企业应当修复。"

@[legal_source] def deliveryText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 61, "2"⟩
  quotation := "建筑工程竣工经验收合格后，方可交付使用；未经验收或者验收不合格的，不得交付使用。"

@[legal_source] def warrantyText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 62, "2"⟩
  quotation := "建筑工程的保修范围应当包括地基基础工程、主体结构工程、屋面防水工程和其他土建工程，以及电气管线、上下水管线的安装工程，供热、供冷系统工程等项目；保修的期限应当按照保证建筑物合理寿命年限内正常使用，维护使用者合法权益的原则确定。具体的保修范围和最低保修期限由国务院规定。"

/-- 未经安全生产教育培训的人员上岗作业，命中第46条禁令。 -/
@[legal_model] def trainingGate : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := trainingText
     methods := [.literal]
     conclusion := "未经安全生产教育培训的人员上岗作业，命中第46条禁令。"
     scopeNote := "未核定培训状态时保持未定，不推定为已培训或未培训。"
     externalFacts := ["已完成安全生产教育培训", "该人员实际上岗作业"] },
   fun trained assigned => trained.not.and assigned⟩

/-- 违章指挥或者违章作业任一成立即触发第47条禁令。 -/
@[legal_model] def violationBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := violationText
     methods := [.literal]
     conclusion := "违章指挥或者违章作业任一成立即触发第47条禁令。"
     scopeNote := "指挥与作业分别核实，未核项不编码为否定。"
     externalFacts := ["违章指挥", "违章作业"] },
   fun command work => command.or work⟩

/-- 作业程序影响人身健康、缺少防护用品或存在危及生命安全行为任一成立时，对应作业人员权利成立。 -/
@[legal_model] def workerRights : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := violationText
     methods := [.literal]
     conclusion := "作业程序影响人身健康、缺少防护用品或存在危及生命安全行为任一成立时，对应作业人员权利成立。"
     scopeNote := "三项权利分属不同情形，析取仅表示任一情形足以触发相应权利。"
     externalFacts := ["作业程序或条件影响人身健康", "未获得安全生产所需防护用品", "存在危及生命安全和人身健康的行为"] },
   fun healthRisk protectiveMissing danger => healthRisk.or (protectiveMissing.or danger)⟩

/-- 依法参加工伤保险并缴纳工伤保险费，方为第48条第一款义务履行。 -/
@[legal_model] def injuryInsuranceCompliance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := injuryInsuranceText
     methods := [.literal]
     conclusion := "依法参加工伤保险并缴纳工伤保险费，方为第48条第一款义务履行。"
     scopeNote := "第二款意外伤害保险属鼓励性规范，不设羁束模型。"
     externalFacts := ["依法为职工参加工伤保险", "已缴纳工伤保险费"] },
   fun enrolled paid => enrolled.and paid⟩

/-- 涉及主体或承重结构变动且设计方案缺失或设计单位相应资质等级不足时，禁止施工。 -/
@[legal_model] def renovationDesignGate : LegalModel (FactStatus → Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := renovationText
     methods := [.literal]
     conclusion := "涉及主体或承重结构变动且设计方案缺失或设计单位相应资质等级不足时，禁止施工。"
     scopeNote := "等级按同一专业由低到高编号，仅作相对比较；设计方案未核时保持未定。"
     externalFacts := ["涉及建筑主体或承重结构变动", "原设计单位或相应资质设计单位等级", "项目所需资质等级", "施工前已提出设计方案"] },
   fun change qualifiedLevel requiredLevel hasPlan => change.and ((hasPlan.and (FactStatus.ofBool (decide (requiredLevel ≤ qualifiedLevel)))).not)⟩

/-- 房屋拆除由具备保证安全条件的单位承担，并由该单位负责人对安全负责。 -/
@[legal_model] def demolitionSafety : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := demolitionText
     methods := [.literal]
     conclusion := "房屋拆除由具备保证安全条件的单位承担，并由该单位负责人对安全负责。"
     scopeNote := "安全条件与负责人安全责任分别核实。"
     externalFacts := ["拆除单位具备保证安全条件", "单位负责人对拆除安全负责"] },
   fun qualified managerAssigned => qualified.and managerAssigned⟩

/-- 施工中发生事故时，采取紧急措施和按国家有关规定及时报告两项羁束义务须同时履行。 -/
@[legal_model] def accidentResponse : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := accidentText
     methods := [.literal]
     conclusion := "施工中发生事故时，采取紧急措施和按国家有关规定及时报告两项羁束义务须同时履行。"
     scopeNote := "及时报告的具体时限由国务院有关规定认定，本模型不臆造天数。"
     externalFacts := ["已采取减少人员伤亡和事故损失的紧急措施", "已按国家有关规定及时向有关部门报告"] },
   fun emergency reported => emergency.and reported⟩

/-- 勘察、设计、施工质量须符合国家安全标准，且现行国家标准须能适应确保建筑安全的要求。 -/
@[legal_model] def safetyStandardConformity : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := safetyStandardText
     methods := [.literal]
     conclusion := "勘察、设计、施工质量须符合国家安全标准，且现行国家标准须能适应确保建筑安全的要求。"
     scopeNote := "具体管理办法由国务院规定；标准 adequacy 须外部认定。"
     externalFacts := ["质量符合国家有关建筑工程安全标准", "现行国家标准能适应确保建筑安全的要求"] },
   fun conforms adequate => conforms.and adequate⟩

/-- 质量体系认证由单位自愿申请，经认证合格后方由认证机构颁发证书。 -/
@[legal_model] def certificationIssuance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := certificationText
     methods := [.literal]
     conclusion := "质量体系认证由单位自愿申请，经认证合格后方由认证机构颁发证书。"
     scopeNote := "认证机构须经法定认可，认可资格由外部认定。"
     externalFacts := ["单位依自愿原则提出申请", "经认证合格"] },
   fun voluntary passed => voluntary.and passed⟩

/-- 建设单位提出降低工程质量要求且设计或施工单位未拒绝时，命中第54条禁止。 -/
@[legal_model] def qualityReductionBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := qualityReductionText
     methods := [.literal]
     conclusion := "建设单位提出降低工程质量要求且设计或施工单位未拒绝时，命中第54条禁止。"
     scopeNote := "建设单位不得以任何理由提出降低质量要求，与拒绝义务分别核实。"
     externalFacts := ["建设单位提出违反质量安全标准、降低工程质量的要求", "设计或施工单位已予拒绝"] },
   fun ownerRequest refused => ownerRequest.and refused.not⟩

/-- 实行总承包且存在分包时，总承包单位就分包工程质量与分包单位承担连带责任。 -/
@[legal_model] def jointQualityLiability : LegalModel (Nat → FactStatus → FactStatus) :=
  ⟨{ source := jointQualityText
     methods := [.literal]
     conclusion := "实行总承包且存在分包时，总承包单位就分包工程质量与分包单位承担连带责任。"
     scopeNote := "按实际分包单位数计数；总承包单位对整体工程质量的责任另行核实。"
     externalFacts := ["实际分包单位数", "分包工程质量责任成立"] },
   fun subcontractCount subcontractorAtFault => subcontractorAtFault.and (FactStatus.ofBool (decide (1 ≤ subcontractCount)))⟩

/-- 勘察、设计文件及所选材料构配件设备的技术指标须同时满足法律法规、质量安全标准、技术规范与合同约定。 -/
@[legal_model] def designFileCompliance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := designFileText
     methods := [.literal]
     conclusion := "勘察、设计文件及所选材料构配件设备的技术指标须同时满足法律法规、质量安全标准、技术规范与合同约定。"
     scopeNote := "材料选用注明指标与符合国家标准分别核实；第57条指定禁令单独建模。"
     externalFacts := ["符合有关法律、行政法规", "符合建筑工程质量安全标准及勘察设计规范", "符合合同约定", "已注明规格型号性能等技术指标并符合国家规定标准"] },
   fun legalStd techSpec contract techIndex => (legalStd.and techSpec).and (contract.and techIndex)⟩

/-- 建筑设计单位对设计文件选用的材料、构配件和设备指定生产厂或供应商任一项即触发第57条禁令。 -/
@[legal_model] def designerDesignationBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := designerDesignationText
     methods := [.literal]
     conclusion := "建筑设计单位对设计文件选用的材料、构配件和设备指定生产厂或供应商任一项即触发第57条禁令。"
     scopeNote := "主体为建筑设计单位，与第25条发包单位指定按主体相对性分列。"
     externalFacts := ["设计单位指定生产厂", "设计单位指定供应商"] },
   fun factory supplier => factory.or supplier⟩

/-- 施工企业须按工程设计图纸和施工技术标准施工，不得偷工减料，不得擅自修改工程设计。 -/
@[legal_model] def constructionCompliance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := constructionText
     methods := [.literal]
     conclusion := "施工企业须按工程设计图纸和施工技术标准施工，不得偷工减料，不得擅自修改工程设计。"
     scopeNote := "设计修改由原设计单位负责，本模型仅核施工企业是否擅自修改。"
     externalFacts := ["按工程设计图纸和施工技术标准施工", "未偷工减料", "未擅自修改工程设计"] },
   fun drawings noShortcut noUnauthorizedChange => (drawings.and noShortcut).and noUnauthorizedChange⟩

/-- 材料、构配件和设备经检验且合格方可使用，不合格不得使用。 -/
@[legal_model] def materialUseGate : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := materialText
     methods := [.literal]
     conclusion := "材料、构配件和设备经检验且合格方可使用，不合格不得使用。"
     scopeNote := "检验与合格分别核实；合格但未经检验仍不放行。"
     externalFacts := ["已按工程设计要求、施工技术标准和合同约定进行检验", "检验结果合格"] },
   fun inspected qualified => inspected.and qualified⟩

/-- 竣工时屋顶、墙面留有渗漏、开裂等已发现质量缺陷且未修复，触发第60条第二款修复义务违反。 -/
@[legal_model] def defectRepairDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := defectRepairText
     methods := [.literal]
     conclusion := "竣工时屋顶、墙面留有渗漏、开裂等已发现质量缺陷且未修复，触发第60条第二款修复义务违反。"
     scopeNote := "合理使用寿命内地基基础与主体结构质量另按第一款核实；缺陷修复状态未核时保持未定。"
     externalFacts := ["竣工时已发现渗漏、开裂等质量缺陷", "建筑施工企业已完成修复"] },
   fun defectFound repaired => defectFound.and repaired.not⟩

/-- 交付竣工验收的工程须资料齐备、经验收且合格，方可交付使用。 -/
@[legal_model] def deliveryGate : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := deliveryText
     methods := [.literal]
     conclusion := "交付竣工验收的工程须资料齐备、经验收且合格，方可交付使用。"
     scopeNote := "未经验收或验收不合格不得交付使用，不得仅凭资料齐备推定可交付。"
     externalFacts := ["有完整工程技术经济资料和经签署的工程保修书并具备其他法定条件", "已组织竣工验收", "验收合格"] },
   fun records accepted qualified => (records.and accepted).and qualified⟩

/-- 缺陷属于法定保修范围且未超过国务院规定的最低保修期限时，质量保修义务成立。 -/
@[legal_model] def warrantyDuty : LegalModel (Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := warrantyText
     methods := [.literal]
     conclusion := "缺陷属于法定保修范围且未超过国务院规定的最低保修期限时，质量保修义务成立。"
     scopeNote := "保修范围为开放列举，具体范围与最低期限由国务院规定并由外部输入，本模型不臆造天数。"
     externalFacts := ["缺陷属于保修范围", "自起算日起已过天数", "国务院规定的对应最低保修期限天数"] },
   fun elapsedDays minDays inScope => inScope.and (FactStatus.ofBool (decide (elapsedDays ≤ minDays)))⟩

theorem training_bar_iff (t a : FactStatus) :
    trainingGate.expected t a = .established ↔ t = .negated ∧ a = .established := by cases t <;> cases a <;> decide

theorem training_bar_negated_iff (t a : FactStatus) :
    trainingGate.expected t a = .negated ↔ t = .established ∨ a = .negated := by cases t <;> cases a <;> decide

theorem training_bar_undetermined_iff (t a : FactStatus) :
    trainingGate.expected t a = .undetermined ↔
    (t = .negated ∧ a = .undetermined) ∨ (t = .undetermined ∧ a ≠ .negated) := by cases t <;> cases a <;> decide

theorem violation_bar_iff (c w : FactStatus) :
    violationBar.expected c w = .established ↔ c = .established ∨ w = .established := by cases c <;> cases w <;> decide

theorem violation_bar_negated_iff (c w : FactStatus) :
    violationBar.expected c w = .negated ↔ c = .negated ∧ w = .negated := by cases c <;> cases w <;> decide

theorem violation_bar_undetermined_iff (c w : FactStatus) :
    violationBar.expected c w = .undetermined ↔
    c ≠ .established ∧ w ≠ .established ∧ (c = .undetermined ∨ w = .undetermined) := by cases c <;> cases w <;> decide

theorem worker_rights_iff (h p d : FactStatus) :
    workerRights.expected h p d = .established ↔ h = .established ∨ p = .established ∨ d = .established := by cases h <;> cases p <;> cases d <;> decide

theorem injury_compliance_iff (e p : FactStatus) :
    injuryInsuranceCompliance.expected e p = .established ↔ e = .established ∧ p = .established := by cases e <;> cases p <;> decide

theorem renovation_bar_iff (c p : FactStatus) (q r : Nat) :
    renovationDesignGate.expected c q r p = .established ↔
    c = .established ∧ (¬ r ≤ q ∨ p = .negated) := by by_cases h : r ≤ q <;> cases c <;> cases p <;> simp [renovationDesignGate, FactStatus.and, FactStatus.not, FactStatus.ofBool, h]

theorem renovation_undetermined (q r : Nat) (h : r ≤ q) :
    renovationDesignGate.expected .established q r .undetermined = .undetermined := by simp [renovationDesignGate, FactStatus.and, FactStatus.not, FactStatus.ofBool, h]

theorem demolition_compliance_iff (q m : FactStatus) :
    demolitionSafety.expected q m = .established ↔ q = .established ∧ m = .established := by cases q <;> cases m <;> decide

theorem accident_response_iff (e r : FactStatus) :
    accidentResponse.expected e r = .established ↔ e = .established ∧ r = .established := by cases e <;> cases r <;> decide

theorem safety_conformity_iff (c a : FactStatus) :
    safetyStandardConformity.expected c a = .established ↔ c = .established ∧ a = .established := by cases c <;> cases a <;> decide

theorem certification_iff (v p : FactStatus) :
    certificationIssuance.expected v p = .established ↔ v = .established ∧ p = .established := by cases v <;> cases p <;> decide

theorem reduction_bar_iff (o r : FactStatus) :
    qualityReductionBar.expected o r = .established ↔ o = .established ∧ r = .negated := by cases o <;> cases r <;> decide

theorem joint_liability_iff (n : Nat) (f : FactStatus) :
    jointQualityLiability.expected n f = .established ↔ f = .established ∧ 1 ≤ n := by by_cases h : 1 ≤ n <;> cases f <;> simp [jointQualityLiability, FactStatus.and, FactStatus.ofBool, h]

theorem no_subcontract_no_joint (f : FactStatus) :
    jointQualityLiability.expected 0 f = .negated := by cases f <;> decide

theorem design_file_iff (l t c i : FactStatus) :
    designFileCompliance.expected l t c i = .established ↔
    l = .established ∧ t = .established ∧ c = .established ∧ i = .established := by cases l <;> cases t <;> cases c <;> cases i <;> decide

theorem designer_designation_iff (f s : FactStatus) :
    designerDesignationBar.expected f s = .established ↔ f = .established ∨ s = .established := by cases f <;> cases s <;> decide

theorem construction_compliance_iff (d n u : FactStatus) :
    constructionCompliance.expected d n u = .established ↔
    d = .established ∧ n = .established ∧ u = .established := by cases d <;> cases n <;> cases u <;> decide

theorem material_gate_iff (i q : FactStatus) :
    materialUseGate.expected i q = .established ↔ i = .established ∧ q = .established := by cases i <;> cases q <;> decide

theorem uninspected_blocks (q : FactStatus) :
    materialUseGate.expected .negated q = .negated ∧
    materialUseGate.expected q .negated = .negated := by cases q <;> decide

theorem material_gate_negated_iff (i q : FactStatus) :
    materialUseGate.expected i q = .negated ↔ i = .negated ∨ q = .negated := by cases i <;> cases q <;> decide

theorem material_gate_undetermined_iff (i q : FactStatus) :
    materialUseGate.expected i q = .undetermined ↔
    i ≠ .negated ∧ q ≠ .negated ∧ (i = .undetermined ∨ q = .undetermined) := by cases i <;> cases q <;> decide

theorem repair_duty_iff (d r : FactStatus) :
    defectRepairDuty.expected d r = .established ↔ d = .established ∧ r = .negated := by cases d <;> cases r <;> decide

theorem delivery_gate_iff (r a q : FactStatus) :
    deliveryGate.expected r a q = .established ↔
    r = .established ∧ a = .established ∧ q = .established := by cases r <;> cases a <;> cases q <;> decide

theorem delivery_without_acceptance (r q : FactStatus) :
    deliveryGate.expected r .negated q = .negated ∧
    deliveryGate.expected r .established .negated = .negated := by cases r <;> cases q <;> decide

theorem warranty_duty_iff (e m : Nat) (s : FactStatus) :
    warrantyDuty.expected e m s = .established ↔ s = .established ∧ e ≤ m := by by_cases h : e ≤ m <;> cases s <;> simp [warrantyDuty, FactStatus.and, FactStatus.ofBool, h]

/-! ## 逐实际记录 NormVerify 机器核验投影（第46—62条） -/

@[legal_model, legal_non_action] inductive NormVerifyClause where
  | nvart46p1r0
  | nvart46p1r1
  | nvart47p1r0
  | nvart47p1r1
  | nvart47p1r2
  | nvart47p1r3
  | nvart47p1r4
  | nvart48p1r0
  | nvart48p1r1
  | nvart49p1r0
  | nvart49p1r1
  | nvart50p1r0
  | nvart50p1r1
  | nvart51p1r0
  | nvart51p1r1
  | nvart52p1r0
  | nvart52p1r1
  | nvart52p2r0
  | nvart53p1r0
  | nvart53p1r1
  | nvart53p1r2
  | nvart54p1r0
  | nvart54p2r0
  | nvart55p1r0
  | nvart55p1r1
  | nvart55p1r2
  | nvart56p1r0
  | nvart56p1r1
  | nvart56p1r2
  | nvart57p1r0
  | nvart58p1r0
  | nvart58p2r0
  | nvart58p2r1
  | nvart58p2r2
  | nvart58p2r3
  | nvart59p1r0
  | nvart59p1r1
  | nvart60p1r0
  | nvart60p2r0
  | nvart60p2r1
  | nvart61p1r0
  | nvart61p2r0
  | nvart61p2r1
  | nvart62p1r0
  | nvart62p2r0
  | nvart62p2r1
  | nvart62p2r2
  deriving DecidableEq, Repr

@[legal_source] def art46p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 46, "1"⟩
  quotation := "建筑施工企业应当建立健全劳动安全生产教育培训制度，加强对职工安全生产的教育培训；"
@[legal_model] def art46p1r0Model : LegalModel (List NormVerifyClause) :=
  art46p1r0Text.literalModel "第46条抽取规范 i_69[0]：建筑施工企业建立健全劳动安全生产教育培训制度，加强对职工安全生产的教育培训。" "仅核对第46条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart46p1r0]
@[legal_model] def art46p1r0Mapping : LegalModel.EnumerationMapping art46p1r0Model :=
  art46p1r0Model.mapSingleExplicit "建筑施工企业应当建立健全劳动安全生产教育培训制度，加强对职工安全生产的教育培训；" [.nvart46p1r0]
@[norm_projection] def art46p1r0Proj : LegalModel.EnumerationProjection art46p1r0Model :=
  art46p1r0Mapping.statement .duty "建筑施工企业" (decode := art46p1r0Mapping.decodeExact "建立健全劳动安全生产教育培训制度，加强对职工安全生产的教育培训" "建筑施工企业应当建立健全劳动安全生产教育培训制度，加强对职工安全生产的教育培训；") (prerequisites := []) (exceptions := [])

@[legal_source] def art46p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 46, "1"⟩
  quotation := "未经安全生产教育培训的人员，不得上岗作业。"
@[legal_model] def art46p1r1Model : LegalModel (List NormVerifyClause) :=
  art46p1r1Text.literalModel "第46条抽取规范 i_69[1]：未经安全生产教育培训的人员不得上岗作业。" "仅核对第46条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart46p1r1]
@[legal_model] def art46p1r1Mapping : LegalModel.EnumerationMapping art46p1r1Model :=
  art46p1r1Model.mapSingleExplicit "未经安全生产教育培训的人员，不得上岗作业。" [.nvart46p1r1]
@[norm_projection] def art46p1r1Proj : LegalModel.EnumerationProjection art46p1r1Model :=
  art46p1r1Mapping.statement .prohibition "未经安全生产教育培训的人员" (decode := art46p1r1Mapping.decodeExact "不得上岗作业" "未经安全生产教育培训的人员，不得上岗作业。") (prerequisites := ["未经安全生产教育培训"]) (exceptions := [])

@[legal_source] def art47p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 47, "1"⟩
  quotation := "建筑施工企业和作业人员在施工过程中，应当遵守有关安全生产的法律、法规和建筑行业安全规章、规程"
@[legal_model] def art47p1r0Model : LegalModel (List NormVerifyClause) :=
  art47p1r0Text.literalModel "第47条抽取规范 i_70[0]：建筑施工企业和作业人员在施工过程中遵守有关安全生产的法律、法规和建筑行业安全规章、规程。" "仅核对第47条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart47p1r0]
@[legal_model] def art47p1r0Mapping : LegalModel.EnumerationMapping art47p1r0Model :=
  art47p1r0Model.mapSingleExplicit "建筑施工企业和作业人员在施工过程中，应当遵守有关安全生产的法律、法规和建筑行业安全规章、规程" [.nvart47p1r0]
@[norm_projection] def art47p1r0Proj : LegalModel.EnumerationProjection art47p1r0Model :=
  art47p1r0Mapping.statement .duty "建筑施工企业和作业人员" (decode := art47p1r0Mapping.decodeExact "在施工过程中遵守有关安全生产的法律、法规和建筑行业安全规章、规程" "建筑施工企业和作业人员在施工过程中，应当遵守有关安全生产的法律、法规和建筑行业安全规章、规程") (prerequisites := ["在施工过程中"]) (exceptions := [])

@[legal_source] def art47p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 47, "1"⟩
  quotation := "不得违章指挥或者违章作业。"
@[legal_model] def art47p1r1Model : LegalModel (List NormVerifyClause) :=
  art47p1r1Text.literalModel "第47条抽取规范 i_70[1]：建筑施工企业和作业人员不得违章指挥或者违章作业。" "仅核对第47条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart47p1r1]
@[legal_model] def art47p1r1Mapping : LegalModel.EnumerationMapping art47p1r1Model :=
  art47p1r1Model.mapSingleExplicit "不得违章指挥或者违章作业。" [.nvart47p1r1]
@[norm_projection] def art47p1r1Proj : LegalModel.EnumerationProjection art47p1r1Model :=
  art47p1r1Mapping.statement .prohibition "建筑施工企业和作业人员" (decode := art47p1r1Mapping.decodeExact "不得违章指挥或者违章作业" "不得违章指挥或者违章作业。") (prerequisites := []) (exceptions := [])

@[legal_source] def art47p1r2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 47, "1"⟩
  quotation := "作业人员有权对影响人身健康的作业程序和作业条件提出改进意见"
@[legal_model] def art47p1r2Model : LegalModel (List NormVerifyClause) :=
  art47p1r2Text.literalModel "第47条抽取规范 i_70[2]：作业人员对影响人身健康的作业程序和作业条件提出改进意见。" "仅核对第47条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart47p1r2]
@[legal_model] def art47p1r2Mapping : LegalModel.EnumerationMapping art47p1r2Model :=
  art47p1r2Model.mapSingleExplicit "作业人员有权对影响人身健康的作业程序和作业条件提出改进意见" [.nvart47p1r2]
@[norm_projection] def art47p1r2Proj : LegalModel.EnumerationProjection art47p1r2Model :=
  art47p1r2Mapping.statement .right "作业人员" (decode := art47p1r2Mapping.decodeExact "对影响人身健康的作业程序和作业条件提出改进意见" "作业人员有权对影响人身健康的作业程序和作业条件提出改进意见") (prerequisites := []) (exceptions := [])

@[legal_source] def art47p1r3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 47, "1"⟩
  quotation := "有权获得安全生产所需的防护用品。"
@[legal_model] def art47p1r3Model : LegalModel (List NormVerifyClause) :=
  art47p1r3Text.literalModel "第47条抽取规范 i_70[3]：作业人员获得安全生产所需的防护用品。" "仅核对第47条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart47p1r3]
@[legal_model] def art47p1r3Mapping : LegalModel.EnumerationMapping art47p1r3Model :=
  art47p1r3Model.mapSingleExplicit "有权获得安全生产所需的防护用品。" [.nvart47p1r3]
@[norm_projection] def art47p1r3Proj : LegalModel.EnumerationProjection art47p1r3Model :=
  art47p1r3Mapping.statement .right "作业人员" (decode := art47p1r3Mapping.decodeExact "获得安全生产所需的防护用品" "有权获得安全生产所需的防护用品。") (prerequisites := []) (exceptions := [])

@[legal_source] def art47p1r4Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 47, "1"⟩
  quotation := "作业人员对危及生命安全和人身健康的行为有权提出批评、检举和控告。"
@[legal_model] def art47p1r4Model : LegalModel (List NormVerifyClause) :=
  art47p1r4Text.literalModel "第47条抽取规范 i_70[4]：作业人员对危及生命安全和人身健康的行为提出批评、检举和控告。" "仅核对第47条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart47p1r4]
@[legal_model] def art47p1r4Mapping : LegalModel.EnumerationMapping art47p1r4Model :=
  art47p1r4Model.mapSingleExplicit "作业人员对危及生命安全和人身健康的行为有权提出批评、检举和控告。" [.nvart47p1r4]
@[norm_projection] def art47p1r4Proj : LegalModel.EnumerationProjection art47p1r4Model :=
  art47p1r4Mapping.statement .right "作业人员" (decode := art47p1r4Mapping.decodeExact "对危及生命安全和人身健康的行为提出批评、检举和控告" "作业人员对危及生命安全和人身健康的行为有权提出批评、检举和控告。") (prerequisites := []) (exceptions := [])

@[legal_source] def art48p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 48, "1"⟩
  quotation := "建筑施工企业应当依法为职工参加工伤保险缴纳工伤保险费。"
@[legal_model] def art48p1r0Model : LegalModel (List NormVerifyClause) :=
  art48p1r0Text.literalModel "第48条抽取规范 i_71[0]：建筑施工企业依法为职工参加工伤保险缴纳工伤保险费。" "仅核对第48条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart48p1r0]
@[legal_model] def art48p1r0Mapping : LegalModel.EnumerationMapping art48p1r0Model :=
  art48p1r0Model.mapSingleExplicit "建筑施工企业应当依法为职工参加工伤保险缴纳工伤保险费。" [.nvart48p1r0]
@[norm_projection] def art48p1r0Proj : LegalModel.EnumerationProjection art48p1r0Model :=
  art48p1r0Mapping.statement .duty "建筑施工企业" (decode := art48p1r0Mapping.decodeExact "依法为职工参加工伤保险缴纳工伤保险费" "建筑施工企业应当依法为职工参加工伤保险缴纳工伤保险费。") (prerequisites := []) (exceptions := [])

@[legal_source] def art48p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 48, "1"⟩
  quotation := "鼓励企业为从事危险作业的职工办理意外伤害保险，支付保险费。"
@[legal_model] def art48p1r1Model : LegalModel (List NormVerifyClause) :=
  art48p1r1Text.literalModel "第48条抽取规范 i_71[1]：建筑施工企业为从事危险作业的职工办理意外伤害保险，支付保险费。" "仅核对第48条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart48p1r1]
@[legal_model] def art48p1r1Mapping : LegalModel.EnumerationMapping art48p1r1Model :=
  art48p1r1Model.mapSingleExplicit "鼓励企业为从事危险作业的职工办理意外伤害保险，支付保险费。" [.nvart48p1r1]
@[norm_projection] def art48p1r1Proj : LegalModel.EnumerationProjection art48p1r1Model :=
  art48p1r1Mapping.statement .permission "建筑施工企业" (decode := art48p1r1Mapping.decodeExact "为从事危险作业的职工办理意外伤害保险，支付保险费" "鼓励企业为从事危险作业的职工办理意外伤害保险，支付保险费。") (prerequisites := []) (exceptions := [])

@[legal_source] def art49p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 49, "1"⟩
  quotation := "涉及建筑主体和承重结构变动的装修工程，建设单位应当在施工前委托原设计单位或者具有相应资质条件的设计单位提出设计方案；"
@[legal_model] def art49p1r0Model : LegalModel (List NormVerifyClause) :=
  art49p1r0Text.literalModel "第49条抽取规范 i_72[0]：建设单位在施工前委托原设计单位或者具有相应资质条件的设计单位提出设计方案。" "仅核对第49条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart49p1r0]
@[legal_model] def art49p1r0Mapping : LegalModel.EnumerationMapping art49p1r0Model :=
  art49p1r0Model.mapSingleExplicit "涉及建筑主体和承重结构变动的装修工程，建设单位应当在施工前委托原设计单位或者具有相应资质条件的设计单位提出设计方案；" [.nvart49p1r0]
@[norm_projection] def art49p1r0Proj : LegalModel.EnumerationProjection art49p1r0Model :=
  art49p1r0Mapping.statement .duty "建设单位" (decode := art49p1r0Mapping.decodeExact "在施工前委托原设计单位或者具有相应资质条件的设计单位提出设计方案" "涉及建筑主体和承重结构变动的装修工程，建设单位应当在施工前委托原设计单位或者具有相应资质条件的设计单位提出设计方案；") (prerequisites := ["涉及建筑主体和承重结构变动的装修工程"]) (exceptions := []) (proceduralTiming := some "施工前")

@[legal_source] def art49p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 49, "1"⟩
  quotation := "没有设计方案的，不得施工。"
@[legal_model] def art49p1r1Model : LegalModel (List NormVerifyClause) :=
  art49p1r1Text.literalModel "第49条抽取规范 i_72[1]：建设单位没有设计方案的，不得施工。" "仅核对第49条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart49p1r1]
@[legal_model] def art49p1r1Mapping : LegalModel.EnumerationMapping art49p1r1Model :=
  art49p1r1Model.mapSingleExplicit "没有设计方案的，不得施工。" [.nvart49p1r1]
@[norm_projection] def art49p1r1Proj : LegalModel.EnumerationProjection art49p1r1Model :=
  art49p1r1Mapping.statement .prohibition "建设单位" (decode := art49p1r1Mapping.decodeExact "没有设计方案的，不得施工" "没有设计方案的，不得施工。") (prerequisites := ["涉及建筑主体和承重结构变动的装修工程"]) (exceptions := [])

@[legal_source] def art50p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 50, "1"⟩
  quotation := "房屋拆除应当由具备保证安全条件的建筑施工单位承担，"
@[legal_model] def art50p1r0Model : LegalModel (List NormVerifyClause) :=
  art50p1r0Text.literalModel "第50条抽取规范 i_73[0]：建筑施工单位房屋拆除应当由具备保证安全条件的建筑施工单位承担。" "仅核对第50条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart50p1r0]
@[legal_model] def art50p1r0Mapping : LegalModel.EnumerationMapping art50p1r0Model :=
  art50p1r0Model.mapSingleExplicit "房屋拆除应当由具备保证安全条件的建筑施工单位承担，" [.nvart50p1r0]
@[norm_projection] def art50p1r0Proj : LegalModel.EnumerationProjection art50p1r0Model :=
  art50p1r0Mapping.statement .duty "建筑施工单位" (decode := art50p1r0Mapping.decodeExact "房屋拆除应当由具备保证安全条件的建筑施工单位承担" "房屋拆除应当由具备保证安全条件的建筑施工单位承担，") (prerequisites := ["房屋拆除"]) (exceptions := [])

@[legal_source] def art50p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 50, "1"⟩
  quotation := "由建筑施工单位负责人对安全负责。"
@[legal_model] def art50p1r1Model : LegalModel (List NormVerifyClause) :=
  art50p1r1Text.literalModel "第50条抽取规范 i_73[1]：建筑施工单位负责人对安全负责。" "仅核对第50条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart50p1r1]
@[legal_model] def art50p1r1Mapping : LegalModel.EnumerationMapping art50p1r1Model :=
  art50p1r1Model.mapSingleExplicit "由建筑施工单位负责人对安全负责。" [.nvart50p1r1]
@[norm_projection] def art50p1r1Proj : LegalModel.EnumerationProjection art50p1r1Model :=
  art50p1r1Mapping.statement .duty "建筑施工单位负责人" (decode := art50p1r1Mapping.decodeExact "对安全负责" "由建筑施工单位负责人对安全负责。") (prerequisites := ["房屋拆除"]) (exceptions := [])

@[legal_source] def art51p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 51, "1"⟩
  quotation := "施工中发生事故时，建筑施工企业应当采取紧急措施减少人员伤亡和事故损失，"
@[legal_model] def art51p1r0Model : LegalModel (List NormVerifyClause) :=
  art51p1r0Text.literalModel "第51条抽取规范 i_74[0]：建筑施工企业采取紧急措施减少人员伤亡和事故损失。" "仅核对第51条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart51p1r0]
@[legal_model] def art51p1r0Mapping : LegalModel.EnumerationMapping art51p1r0Model :=
  art51p1r0Model.mapSingleExplicit "施工中发生事故时，建筑施工企业应当采取紧急措施减少人员伤亡和事故损失，" [.nvart51p1r0]
@[norm_projection] def art51p1r0Proj : LegalModel.EnumerationProjection art51p1r0Model :=
  art51p1r0Mapping.statement .duty "建筑施工企业" (decode := art51p1r0Mapping.decodeExact "采取紧急措施减少人员伤亡和事故损失" "施工中发生事故时，建筑施工企业应当采取紧急措施减少人员伤亡和事故损失，") (prerequisites := ["施工中发生事故"]) (exceptions := []) (proceduralTiming := some "施工中发生事故时")

@[legal_source] def art51p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 51, "1"⟩
  quotation := "并按照国家有关规定及时向有关部门报告。"
@[legal_model] def art51p1r1Model : LegalModel (List NormVerifyClause) :=
  art51p1r1Text.literalModel "第51条抽取规范 i_74[1]：建筑施工企业按照国家有关规定及时向有关部门报告。" "仅核对第51条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart51p1r1]
@[legal_model] def art51p1r1Mapping : LegalModel.EnumerationMapping art51p1r1Model :=
  art51p1r1Model.mapSingleExplicit "并按照国家有关规定及时向有关部门报告。" [.nvart51p1r1]
@[norm_projection] def art51p1r1Proj : LegalModel.EnumerationProjection art51p1r1Model :=
  art51p1r1Mapping.statement .duty "建筑施工企业" (decode := art51p1r1Mapping.decodeExact "按照国家有关规定及时向有关部门报告" "并按照国家有关规定及时向有关部门报告。") (prerequisites := ["施工中发生事故"]) (exceptions := []) (proceduralTiming := some "及时")

@[legal_source] def art52p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 52, "1"⟩
  quotation := "建筑工程勘察、设计、施工的质量必须符合国家有关建筑工程安全标准的要求，"
@[legal_model] def art52p1r0Model : LegalModel (List NormVerifyClause) :=
  art52p1r0Text.literalModel "第52条抽取规范 i_75[0]：建筑工程勘察、设计、施工单位质量必须符合国家有关建筑工程安全标准的要求。" "仅核对第52条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart52p1r0]
@[legal_model] def art52p1r0Mapping : LegalModel.EnumerationMapping art52p1r0Model :=
  art52p1r0Model.mapSingleExplicit "建筑工程勘察、设计、施工的质量必须符合国家有关建筑工程安全标准的要求，" [.nvart52p1r0]
@[norm_projection] def art52p1r0Proj : LegalModel.EnumerationProjection art52p1r0Model :=
  art52p1r0Mapping.statement .duty "建筑工程勘察、设计、施工单位" (decode := art52p1r0Mapping.decodeExact "质量必须符合国家有关建筑工程安全标准的要求" "建筑工程勘察、设计、施工的质量必须符合国家有关建筑工程安全标准的要求，") (prerequisites := []) (exceptions := [])

@[legal_source] def art52p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 52, "1"⟩
  quotation := "具体管理办法由国务院规定。"
@[legal_model] def art52p1r1Model : LegalModel (List NormVerifyClause) :=
  art52p1r1Text.literalModel "第52条抽取规范 i_75[1]：国务院规定具体管理办法。" "仅核对第52条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart52p1r1]
@[legal_model] def art52p1r1Mapping : LegalModel.EnumerationMapping art52p1r1Model :=
  art52p1r1Model.mapSingleExplicit "具体管理办法由国务院规定。" [.nvart52p1r1]
@[norm_projection] def art52p1r1Proj : LegalModel.EnumerationProjection art52p1r1Model :=
  art52p1r1Mapping.statement .authority "国务院" (decode := art52p1r1Mapping.decodeExact "规定具体管理办法" "具体管理办法由国务院规定。") (prerequisites := []) (exceptions := [])

@[legal_source] def art52p2r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 52, "2"⟩
  quotation := "有关建筑工程安全的国家标准不能适应确保建筑安全的要求时，应当及时修订。"
@[legal_model] def art52p2r0Model : LegalModel (List NormVerifyClause) :=
  art52p2r0Text.literalModel "第52条抽取规范 i_76[0]：有关国家机关及时修订有关建筑工程安全的国家标准。" "仅核对第52条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart52p2r0]
@[legal_model] def art52p2r0Mapping : LegalModel.EnumerationMapping art52p2r0Model :=
  art52p2r0Model.mapSingleExplicit "有关建筑工程安全的国家标准不能适应确保建筑安全的要求时，应当及时修订。" [.nvart52p2r0]
@[norm_projection] def art52p2r0Proj : LegalModel.EnumerationProjection art52p2r0Model :=
  art52p2r0Mapping.statement .duty "有关国家机关" (decode := art52p2r0Mapping.decodeExact "及时修订有关建筑工程安全的国家标准" "有关建筑工程安全的国家标准不能适应确保建筑安全的要求时，应当及时修订。") (prerequisites := ["有关建筑工程安全的国家标准不能适应确保建筑安全的要求"]) (exceptions := []) (proceduralTiming := some "及时")

@[legal_source] def art53p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 53, "1"⟩
  quotation := "国家对从事建筑活动的单位推行质量体系认证制度。"
@[legal_model] def art53p1r0Model : LegalModel (List NormVerifyClause) :=
  art53p1r0Text.literalModel "第53条抽取规范 i_77[0]：国家对从事建筑活动的单位推行质量体系认证制度。" "仅核对第53条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart53p1r0]
@[legal_model] def art53p1r0Mapping : LegalModel.EnumerationMapping art53p1r0Model :=
  art53p1r0Model.mapSingleExplicit "国家对从事建筑活动的单位推行质量体系认证制度。" [.nvart53p1r0]
@[norm_projection] def art53p1r0Proj : LegalModel.EnumerationProjection art53p1r0Model :=
  art53p1r0Mapping.statement .other "国家" (decode := art53p1r0Mapping.decodeExact "对从事建筑活动的单位推行质量体系认证制度" "国家对从事建筑活动的单位推行质量体系认证制度。") (prerequisites := []) (exceptions := [])

@[legal_source] def art53p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 53, "1"⟩
  quotation := "从事建筑活动的单位根据自愿原则可以向国务院产品质量监督管理部门或者国务院产品质量监督管理部门授权的部门认可的认证机构申请质量体系认证。"
@[legal_model] def art53p1r1Model : LegalModel (List NormVerifyClause) :=
  art53p1r1Text.literalModel "第53条抽取规范 i_77[1]：从事建筑活动的单位根据自愿原则向国务院产品质量监督管理部门或者国务院产品质量监督管理部门授权的部门认可的认证机构申请质量体系认证。" "仅核对第53条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart53p1r1]
@[legal_model] def art53p1r1Mapping : LegalModel.EnumerationMapping art53p1r1Model :=
  art53p1r1Model.mapSingleExplicit "从事建筑活动的单位根据自愿原则可以向国务院产品质量监督管理部门或者国务院产品质量监督管理部门授权的部门认可的认证机构申请质量体系认证。" [.nvart53p1r1]
@[norm_projection] def art53p1r1Proj : LegalModel.EnumerationProjection art53p1r1Model :=
  art53p1r1Mapping.statement .permission "从事建筑活动的单位" (decode := art53p1r1Mapping.decodeExact "根据自愿原则向国务院产品质量监督管理部门或者国务院产品质量监督管理部门授权的部门认可的认证机构申请质量体系认证" "从事建筑活动的单位根据自愿原则可以向国务院产品质量监督管理部门或者国务院产品质量监督管理部门授权的部门认可的认证机构申请质量体系认证。") (prerequisites := ["根据自愿原则"]) (exceptions := [])

@[legal_source] def art53p1r2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 53, "1"⟩
  quotation := "经认证合格的，由认证机构颁发质量体系认证证书。"
@[legal_model] def art53p1r2Model : LegalModel (List NormVerifyClause) :=
  art53p1r2Text.literalModel "第53条抽取规范 i_77[2]：认证机构对经认证合格的颁发质量体系认证证书。" "仅核对第53条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart53p1r2]
@[legal_model] def art53p1r2Mapping : LegalModel.EnumerationMapping art53p1r2Model :=
  art53p1r2Model.mapSingleExplicit "经认证合格的，由认证机构颁发质量体系认证证书。" [.nvart53p1r2]
@[norm_projection] def art53p1r2Proj : LegalModel.EnumerationProjection art53p1r2Model :=
  art53p1r2Mapping.statement .duty "认证机构" (decode := art53p1r2Mapping.decodeExact "对经认证合格的颁发质量体系认证证书" "经认证合格的，由认证机构颁发质量体系认证证书。") (prerequisites := ["经认证合格"]) (exceptions := [])

@[legal_source] def art54p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 54, "1"⟩
  quotation := "建设单位不得以任何理由，要求建筑设计单位或者建筑施工企业在工程设计或者施工作业中，违反法律、行政法规和建筑工程质量、安全标准，降低工程质量。"
@[legal_model] def art54p1r0Model : LegalModel (List NormVerifyClause) :=
  art54p1r0Text.literalModel "第54条抽取规范 i_78[0]：建设单位以任何理由要求建筑设计单位或者建筑施工企业在工程设计或者施工作业中，违反法律、行政法规和建筑工程质量、安全标准，降低工程质量。" "仅核对第54条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart54p1r0]
@[legal_model] def art54p1r0Mapping : LegalModel.EnumerationMapping art54p1r0Model :=
  art54p1r0Model.mapSingleExplicit "建设单位不得以任何理由，要求建筑设计单位或者建筑施工企业在工程设计或者施工作业中，违反法律、行政法规和建筑工程质量、安全标准，降低工程质量。" [.nvart54p1r0]
@[norm_projection] def art54p1r0Proj : LegalModel.EnumerationProjection art54p1r0Model :=
  art54p1r0Mapping.statement .prohibition "建设单位" (decode := art54p1r0Mapping.decodeExact "以任何理由要求建筑设计单位或者建筑施工企业在工程设计或者施工作业中，违反法律、行政法规和建筑工程质量、安全标准，降低工程质量" "建设单位不得以任何理由，要求建筑设计单位或者建筑施工企业在工程设计或者施工作业中，违反法律、行政法规和建筑工程质量、安全标准，降低工程质量。") (prerequisites := []) (exceptions := [])

@[legal_source] def art54p2r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 54, "2"⟩
  quotation := "建筑设计单位和建筑施工企业对建设单位违反前款规定提出的降低工程质量的要求，应当予以拒绝。"
@[legal_model] def art54p2r0Model : LegalModel (List NormVerifyClause) :=
  art54p2r0Text.literalModel "第54条抽取规范 i_79[0]：建筑设计单位和建筑施工企业对建设单位违反前款规定提出的降低工程质量的要求予以拒绝。" "仅核对第54条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart54p2r0]
@[legal_model] def art54p2r0Mapping : LegalModel.EnumerationMapping art54p2r0Model :=
  art54p2r0Model.mapSingleExplicit "建筑设计单位和建筑施工企业对建设单位违反前款规定提出的降低工程质量的要求，应当予以拒绝。" [.nvart54p2r0]
@[norm_projection] def art54p2r0Proj : LegalModel.EnumerationProjection art54p2r0Model :=
  art54p2r0Mapping.statement .duty "建筑设计单位和建筑施工企业" (decode := art54p2r0Mapping.decodeExact "对建设单位违反前款规定提出的降低工程质量的要求予以拒绝" "建筑设计单位和建筑施工企业对建设单位违反前款规定提出的降低工程质量的要求，应当予以拒绝。") (prerequisites := ["建设单位违反前款规定提出降低工程质量的要求"]) (exceptions := [])

@[legal_source] def art55p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 55, "1"⟩
  quotation := "建筑工程实行总承包的，工程质量由工程总承包单位负责，"
@[legal_model] def art55p1r0Model : LegalModel (List NormVerifyClause) :=
  art55p1r0Text.literalModel "第55条抽取规范 i_80[0]：工程总承包单位对工程质量负责。" "仅核对第55条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart55p1r0]
@[legal_model] def art55p1r0Mapping : LegalModel.EnumerationMapping art55p1r0Model :=
  art55p1r0Model.mapSingleExplicit "建筑工程实行总承包的，工程质量由工程总承包单位负责，" [.nvart55p1r0]
@[norm_projection] def art55p1r0Proj : LegalModel.EnumerationProjection art55p1r0Model :=
  art55p1r0Mapping.statement .duty "工程总承包单位" (decode := art55p1r0Mapping.decodeExact "对工程质量负责" "建筑工程实行总承包的，工程质量由工程总承包单位负责，") (prerequisites := ["建筑工程实行总承包"]) (exceptions := [])

@[legal_source] def art55p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 55, "1"⟩
  quotation := "总承包单位将建筑工程分包给其他单位的，应当对分包工程的质量与分包单位承担连带责任。"
@[legal_model] def art55p1r1Model : LegalModel (List NormVerifyClause) :=
  art55p1r1Text.literalModel "第55条抽取规范 i_80[1]：总承包单位对分包工程的质量与分包单位承担连带责任。" "仅核对第55条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart55p1r1]
@[legal_model] def art55p1r1Mapping : LegalModel.EnumerationMapping art55p1r1Model :=
  art55p1r1Model.mapSingleExplicit "总承包单位将建筑工程分包给其他单位的，应当对分包工程的质量与分包单位承担连带责任。" [.nvart55p1r1]
@[norm_projection] def art55p1r1Proj : LegalModel.EnumerationProjection art55p1r1Model :=
  art55p1r1Mapping.statement .duty "总承包单位" (decode := art55p1r1Mapping.decodeExact "对分包工程的质量与分包单位承担连带责任" "总承包单位将建筑工程分包给其他单位的，应当对分包工程的质量与分包单位承担连带责任。") (prerequisites := ["总承包单位将建筑工程分包给其他单位"]) (exceptions := [])

@[legal_source] def art55p1r2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 55, "1"⟩
  quotation := "分包单位应当接受总承包单位的质量管理。"
@[legal_model] def art55p1r2Model : LegalModel (List NormVerifyClause) :=
  art55p1r2Text.literalModel "第55条抽取规范 i_80[2]：分包单位接受总承包单位的质量管理。" "仅核对第55条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart55p1r2]
@[legal_model] def art55p1r2Mapping : LegalModel.EnumerationMapping art55p1r2Model :=
  art55p1r2Model.mapSingleExplicit "分包单位应当接受总承包单位的质量管理。" [.nvart55p1r2]
@[norm_projection] def art55p1r2Proj : LegalModel.EnumerationProjection art55p1r2Model :=
  art55p1r2Mapping.statement .duty "分包单位" (decode := art55p1r2Mapping.decodeExact "接受总承包单位的质量管理" "分包单位应当接受总承包单位的质量管理。") (prerequisites := []) (exceptions := [])

@[legal_source] def art56p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 56, "1"⟩
  quotation := "建筑工程的勘察、设计单位必须对其勘察、设计的质量负责。"
@[legal_model] def art56p1r0Model : LegalModel (List NormVerifyClause) :=
  art56p1r0Text.literalModel "第56条抽取规范 i_81[0]：建筑工程的勘察、设计单位对其勘察、设计的质量负责。" "仅核对第56条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart56p1r0]
@[legal_model] def art56p1r0Mapping : LegalModel.EnumerationMapping art56p1r0Model :=
  art56p1r0Model.mapSingleExplicit "建筑工程的勘察、设计单位必须对其勘察、设计的质量负责。" [.nvart56p1r0]
@[norm_projection] def art56p1r0Proj : LegalModel.EnumerationProjection art56p1r0Model :=
  art56p1r0Mapping.statement .duty "建筑工程的勘察、设计单位" (decode := art56p1r0Mapping.decodeExact "对其勘察、设计的质量负责" "建筑工程的勘察、设计单位必须对其勘察、设计的质量负责。") (prerequisites := []) (exceptions := [])

@[legal_source] def art56p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 56, "1"⟩
  quotation := "勘察、设计文件应当符合有关法律、行政法规的规定和建筑工程质量、安全标准、建筑工程勘察、设计技术规范以及合同的约定。"
@[legal_model] def art56p1r1Model : LegalModel (List NormVerifyClause) :=
  art56p1r1Text.literalModel "第56条抽取规范 i_81[1]：勘察、设计单位勘察、设计文件应当符合有关法律、行政法规的规定和建筑工程质量、安全标准、建筑工程勘察、设计技术规范以及合同的约定。" "仅核对第56条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart56p1r1]
@[legal_model] def art56p1r1Mapping : LegalModel.EnumerationMapping art56p1r1Model :=
  art56p1r1Model.mapSingleExplicit "勘察、设计文件应当符合有关法律、行政法规的规定和建筑工程质量、安全标准、建筑工程勘察、设计技术规范以及合同的约定。" [.nvart56p1r1]
@[norm_projection] def art56p1r1Proj : LegalModel.EnumerationProjection art56p1r1Model :=
  art56p1r1Mapping.statement .duty "勘察、设计单位" (decode := art56p1r1Mapping.decodeExact "勘察、设计文件应当符合有关法律、行政法规的规定和建筑工程质量、安全标准、建筑工程勘察、设计技术规范以及合同的约定" "勘察、设计文件应当符合有关法律、行政法规的规定和建筑工程质量、安全标准、建筑工程勘察、设计技术规范以及合同的约定。") (prerequisites := []) (exceptions := [])

@[legal_source] def art56p1r2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 56, "1"⟩
  quotation := "设计文件选用的建筑材料、建筑构配件和设备，应当注明其规格、型号、性能等技术指标，其质量要求必须符合国家规定的标准。"
@[legal_model] def art56p1r2Model : LegalModel (List NormVerifyClause) :=
  art56p1r2Text.literalModel "第56条抽取规范 i_81[2]：设计单位设计文件选用的建筑材料、建筑构配件和设备，应当注明其规格、型号、性能等技术指标，其质量要求必须符合国家规定的标准。" "仅核对第56条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart56p1r2]
@[legal_model] def art56p1r2Mapping : LegalModel.EnumerationMapping art56p1r2Model :=
  art56p1r2Model.mapSingleExplicit "设计文件选用的建筑材料、建筑构配件和设备，应当注明其规格、型号、性能等技术指标，其质量要求必须符合国家规定的标准。" [.nvart56p1r2]
@[norm_projection] def art56p1r2Proj : LegalModel.EnumerationProjection art56p1r2Model :=
  art56p1r2Mapping.statement .duty "设计单位" (decode := art56p1r2Mapping.decodeExact "设计文件选用的建筑材料、建筑构配件和设备，应当注明其规格、型号、性能等技术指标，其质量要求必须符合国家规定的标准" "设计文件选用的建筑材料、建筑构配件和设备，应当注明其规格、型号、性能等技术指标，其质量要求必须符合国家规定的标准。") (prerequisites := []) (exceptions := [])

@[legal_source] def art57p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 57, "1"⟩
  quotation := "建筑设计单位对设计文件选用的建筑材料、建筑构配件和设备，不得指定生产厂、供应商。"
@[legal_model] def art57p1r0Model : LegalModel (List NormVerifyClause) :=
  art57p1r0Text.literalModel "第57条抽取规范 i_82[0]：建筑设计单位对设计文件选用的建筑材料、建筑构配件和设备指定生产厂、供应商。" "仅核对第57条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart57p1r0]
@[legal_model] def art57p1r0Mapping : LegalModel.EnumerationMapping art57p1r0Model :=
  art57p1r0Model.mapSingleExplicit "建筑设计单位对设计文件选用的建筑材料、建筑构配件和设备，不得指定生产厂、供应商。" [.nvart57p1r0]
@[norm_projection] def art57p1r0Proj : LegalModel.EnumerationProjection art57p1r0Model :=
  art57p1r0Mapping.statement .prohibition "建筑设计单位" (decode := art57p1r0Mapping.decodeExact "对设计文件选用的建筑材料、建筑构配件和设备指定生产厂、供应商" "建筑设计单位对设计文件选用的建筑材料、建筑构配件和设备，不得指定生产厂、供应商。") (prerequisites := []) (exceptions := [])

@[legal_source] def art58p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "1"⟩
  quotation := "建筑施工企业对工程的施工质量负责。"
@[legal_model] def art58p1r0Model : LegalModel (List NormVerifyClause) :=
  art58p1r0Text.literalModel "第58条抽取规范 i_83[0]：建筑施工企业对工程的施工质量负责。" "仅核对第58条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart58p1r0]
@[legal_model] def art58p1r0Mapping : LegalModel.EnumerationMapping art58p1r0Model :=
  art58p1r0Model.mapSingleExplicit "建筑施工企业对工程的施工质量负责。" [.nvart58p1r0]
@[norm_projection] def art58p1r0Proj : LegalModel.EnumerationProjection art58p1r0Model :=
  art58p1r0Mapping.statement .duty "建筑施工企业" (decode := art58p1r0Mapping.decodeExact "对工程的施工质量负责" "建筑施工企业对工程的施工质量负责。") (prerequisites := []) (exceptions := [])

@[legal_source] def art58p2r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "2"⟩
  quotation := "建筑施工企业必须按照工程设计图纸和施工技术标准施工，"
@[legal_model] def art58p2r0Model : LegalModel (List NormVerifyClause) :=
  art58p2r0Text.literalModel "第58条抽取规范 i_84[0]：建筑施工企业按照工程设计图纸和施工技术标准施工。" "仅核对第58条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart58p2r0]
@[legal_model] def art58p2r0Mapping : LegalModel.EnumerationMapping art58p2r0Model :=
  art58p2r0Model.mapSingleExplicit "建筑施工企业必须按照工程设计图纸和施工技术标准施工，" [.nvart58p2r0]
@[norm_projection] def art58p2r0Proj : LegalModel.EnumerationProjection art58p2r0Model :=
  art58p2r0Mapping.statement .duty "建筑施工企业" (decode := art58p2r0Mapping.decodeExact "按照工程设计图纸和施工技术标准施工" "建筑施工企业必须按照工程设计图纸和施工技术标准施工，") (prerequisites := []) (exceptions := [])

@[legal_source] def art58p2r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "2"⟩
  quotation := "不得偷工减料。"
@[legal_model] def art58p2r1Model : LegalModel (List NormVerifyClause) :=
  art58p2r1Text.literalModel "第58条抽取规范 i_84[1]：建筑施工企业偷工减料。" "仅核对第58条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart58p2r1]
@[legal_model] def art58p2r1Mapping : LegalModel.EnumerationMapping art58p2r1Model :=
  art58p2r1Model.mapSingleExplicit "不得偷工减料。" [.nvart58p2r1]
@[norm_projection] def art58p2r1Proj : LegalModel.EnumerationProjection art58p2r1Model :=
  art58p2r1Mapping.statement .prohibition "建筑施工企业" (decode := art58p2r1Mapping.decodeExact "偷工减料" "不得偷工减料。") (prerequisites := []) (exceptions := [])

@[legal_source] def art58p2r2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "2"⟩
  quotation := "工程设计的修改由原设计单位负责，"
@[legal_model] def art58p2r2Model : LegalModel (List NormVerifyClause) :=
  art58p2r2Text.literalModel "第58条抽取规范 i_84[2]：原设计单位负责工程设计的修改。" "仅核对第58条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart58p2r2]
@[legal_model] def art58p2r2Mapping : LegalModel.EnumerationMapping art58p2r2Model :=
  art58p2r2Model.mapSingleExplicit "工程设计的修改由原设计单位负责，" [.nvart58p2r2]
@[norm_projection] def art58p2r2Proj : LegalModel.EnumerationProjection art58p2r2Model :=
  art58p2r2Mapping.statement .duty "原设计单位" (decode := art58p2r2Mapping.decodeExact "负责工程设计的修改" "工程设计的修改由原设计单位负责，") (prerequisites := ["工程设计的修改"]) (exceptions := [])

@[legal_source] def art58p2r3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "2"⟩
  quotation := "建筑施工企业不得擅自修改工程设计。"
@[legal_model] def art58p2r3Model : LegalModel (List NormVerifyClause) :=
  art58p2r3Text.literalModel "第58条抽取规范 i_84[3]：建筑施工企业擅自修改工程设计。" "仅核对第58条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart58p2r3]
@[legal_model] def art58p2r3Mapping : LegalModel.EnumerationMapping art58p2r3Model :=
  art58p2r3Model.mapSingleExplicit "建筑施工企业不得擅自修改工程设计。" [.nvart58p2r3]
@[norm_projection] def art58p2r3Proj : LegalModel.EnumerationProjection art58p2r3Model :=
  art58p2r3Mapping.statement .prohibition "建筑施工企业" (decode := art58p2r3Mapping.decodeExact "擅自修改工程设计" "建筑施工企业不得擅自修改工程设计。") (prerequisites := []) (exceptions := [])

@[legal_source] def art59p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 59, "1"⟩
  quotation := "建筑施工企业必须按照工程设计要求、施工技术标准和合同的约定，对建筑材料、建筑构配件和设备进行检验，"
@[legal_model] def art59p1r0Model : LegalModel (List NormVerifyClause) :=
  art59p1r0Text.literalModel "第59条抽取规范 i_85[0]：建筑施工企业按照工程设计要求、施工技术标准和合同的约定，对建筑材料、建筑构配件和设备进行检验。" "仅核对第59条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart59p1r0]
@[legal_model] def art59p1r0Mapping : LegalModel.EnumerationMapping art59p1r0Model :=
  art59p1r0Model.mapSingleExplicit "建筑施工企业必须按照工程设计要求、施工技术标准和合同的约定，对建筑材料、建筑构配件和设备进行检验，" [.nvart59p1r0]
@[norm_projection] def art59p1r0Proj : LegalModel.EnumerationProjection art59p1r0Model :=
  art59p1r0Mapping.statement .duty "建筑施工企业" (decode := art59p1r0Mapping.decodeExact "按照工程设计要求、施工技术标准和合同的约定，对建筑材料、建筑构配件和设备进行检验" "建筑施工企业必须按照工程设计要求、施工技术标准和合同的约定，对建筑材料、建筑构配件和设备进行检验，") (prerequisites := []) (exceptions := [])

@[legal_source] def art59p1r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 59, "1"⟩
  quotation := "不合格的不得使用。"
@[legal_model] def art59p1r1Model : LegalModel (List NormVerifyClause) :=
  art59p1r1Text.literalModel "第59条抽取规范 i_85[1]：建筑施工企业使用不合格的建筑材料、建筑构配件和设备。" "仅核对第59条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart59p1r1]
@[legal_model] def art59p1r1Mapping : LegalModel.EnumerationMapping art59p1r1Model :=
  art59p1r1Model.mapSingleExplicit "不合格的不得使用。" [.nvart59p1r1]
@[norm_projection] def art59p1r1Proj : LegalModel.EnumerationProjection art59p1r1Model :=
  art59p1r1Mapping.statement .prohibition "建筑施工企业" (decode := art59p1r1Mapping.decodeExact "使用不合格的建筑材料、建筑构配件和设备" "不合格的不得使用。") (prerequisites := ["建筑材料、建筑构配件和设备不合格"]) (exceptions := [])

@[legal_source] def art60p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 60, "1"⟩
  quotation := "建筑物在合理使用寿命内，必须确保地基基础工程和主体结构的质量。"
@[legal_model] def art60p1r0Model : LegalModel (List NormVerifyClause) :=
  art60p1r0Text.literalModel "第60条抽取规范 i_86[0]：建设单位确保地基基础工程和主体结构的质量。" "仅核对第60条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart60p1r0]
@[legal_model] def art60p1r0Mapping : LegalModel.EnumerationMapping art60p1r0Model :=
  art60p1r0Model.mapSingleExplicit "建筑物在合理使用寿命内，必须确保地基基础工程和主体结构的质量。" [.nvart60p1r0]
@[norm_projection] def art60p1r0Proj : LegalModel.EnumerationProjection art60p1r0Model :=
  art60p1r0Mapping.statement .duty "建设单位" (decode := art60p1r0Mapping.decodeExact "确保地基基础工程和主体结构的质量" "建筑物在合理使用寿命内，必须确保地基基础工程和主体结构的质量。") (prerequisites := ["建筑物在合理使用寿命内"]) (exceptions := []) (proceduralTiming := some "合理使用寿命内")

@[legal_source] def art60p2r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 60, "2"⟩
  quotation := "建筑工程竣工时，屋顶、墙面不得留有渗漏、开裂等质量缺陷；"
@[legal_model] def art60p2r0Model : LegalModel (List NormVerifyClause) :=
  art60p2r0Text.literalModel "第60条抽取规范 i_87[0]：建设单位建筑工程竣工时，屋顶、墙面留有渗漏、开裂等质量缺陷。" "仅核对第60条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart60p2r0]
@[legal_model] def art60p2r0Mapping : LegalModel.EnumerationMapping art60p2r0Model :=
  art60p2r0Model.mapSingleExplicit "建筑工程竣工时，屋顶、墙面不得留有渗漏、开裂等质量缺陷；" [.nvart60p2r0]
@[norm_projection] def art60p2r0Proj : LegalModel.EnumerationProjection art60p2r0Model :=
  art60p2r0Mapping.statement .prohibition "建设单位" (decode := art60p2r0Mapping.decodeExact "建筑工程竣工时，屋顶、墙面留有渗漏、开裂等质量缺陷" "建筑工程竣工时，屋顶、墙面不得留有渗漏、开裂等质量缺陷；") (prerequisites := ["建筑工程竣工时"]) (exceptions := []) (proceduralTiming := some "竣工时")

@[legal_source] def art60p2r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 60, "2"⟩
  quotation := "对已发现的质量缺陷，建筑施工企业应当修复。"
@[legal_model] def art60p2r1Model : LegalModel (List NormVerifyClause) :=
  art60p2r1Text.literalModel "第60条抽取规范 i_87[1]：建筑施工企业修复已发现的质量缺陷。" "仅核对第60条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart60p2r1]
@[legal_model] def art60p2r1Mapping : LegalModel.EnumerationMapping art60p2r1Model :=
  art60p2r1Model.mapSingleExplicit "对已发现的质量缺陷，建筑施工企业应当修复。" [.nvart60p2r1]
@[norm_projection] def art60p2r1Proj : LegalModel.EnumerationProjection art60p2r1Model :=
  art60p2r1Mapping.statement .duty "建筑施工企业" (decode := art60p2r1Mapping.decodeExact "修复已发现的质量缺陷" "对已发现的质量缺陷，建筑施工企业应当修复。") (prerequisites := ["已发现质量缺陷"]) (exceptions := [])

@[legal_source] def art61p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 61, "1"⟩
  quotation := "交付竣工验收的建筑工程，必须符合规定的建筑工程质量标准，有完整的工程技术经济资料和经签署的工程保修书，并具备国家规定的其他竣工条件。"
@[legal_model] def art61p1r0Model : LegalModel (List NormVerifyClause) :=
  art61p1r0Text.literalModel "第61条抽取规范 i_88[0]：交付竣工验收的建筑工程必须符合规定的建筑工程质量标准，有完整的工程技术经济资料和经签署的工程保修书，并具备国家规定的其他竣工条件。" "仅核对第61条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart61p1r0]
@[legal_model] def art61p1r0Mapping : LegalModel.EnumerationMapping art61p1r0Model :=
  art61p1r0Model.mapSingleExplicit "交付竣工验收的建筑工程，必须符合规定的建筑工程质量标准，有完整的工程技术经济资料和经签署的工程保修书，并具备国家规定的其他竣工条件。" [.nvart61p1r0]
@[norm_projection] def art61p1r0Proj : LegalModel.EnumerationProjection art61p1r0Model :=
  art61p1r0Mapping.statement .duty "交付竣工验收的建筑工程" (decode := art61p1r0Mapping.decodeExact "必须符合规定的建筑工程质量标准，有完整的工程技术经济资料和经签署的工程保修书，并具备国家规定的其他竣工条件" "交付竣工验收的建筑工程，必须符合规定的建筑工程质量标准，有完整的工程技术经济资料和经签署的工程保修书，并具备国家规定的其他竣工条件。") (prerequisites := ["交付竣工验收"]) (exceptions := [])

@[legal_source] def art61p2r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 61, "2"⟩
  quotation := "建筑工程竣工经验收合格后，方可交付使用；"
@[legal_model] def art61p2r0Model : LegalModel (List NormVerifyClause) :=
  art61p2r0Text.literalModel "第61条抽取规范 i_89[0]：建筑工程竣工经验收合格后，方可交付使用。" "仅核对第61条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart61p2r0]
@[legal_model] def art61p2r0Mapping : LegalModel.EnumerationMapping art61p2r0Model :=
  art61p2r0Model.mapSingleExplicit "建筑工程竣工经验收合格后，方可交付使用；" [.nvart61p2r0]
@[norm_projection] def art61p2r0Proj : LegalModel.EnumerationProjection art61p2r0Model :=
  art61p2r0Mapping.statement .permission "建筑工程" (decode := art61p2r0Mapping.decodeExact "竣工经验收合格后，方可交付使用" "建筑工程竣工经验收合格后，方可交付使用；") (prerequisites := ["竣工经验收合格"]) (exceptions := [])

@[legal_source] def art61p2r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 61, "2"⟩
  quotation := "未经验收或者验收不合格的，不得交付使用。"
@[legal_model] def art61p2r1Model : LegalModel (List NormVerifyClause) :=
  art61p2r1Text.literalModel "第61条抽取规范 i_89[1]：建筑工程未经验收或者验收不合格的，不得交付使用。" "仅核对第61条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart61p2r1]
@[legal_model] def art61p2r1Mapping : LegalModel.EnumerationMapping art61p2r1Model :=
  art61p2r1Model.mapSingleExplicit "未经验收或者验收不合格的，不得交付使用。" [.nvart61p2r1]
@[norm_projection] def art61p2r1Proj : LegalModel.EnumerationProjection art61p2r1Model :=
  art61p2r1Mapping.statement .prohibition "建筑工程" (decode := art61p2r1Mapping.decodeExact "未经验收或者验收不合格的，不得交付使用" "未经验收或者验收不合格的，不得交付使用。") (prerequisites := ["未经验收或者验收不合格"]) (exceptions := [])

@[legal_source] def art62p1r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 62, "1"⟩
  quotation := "建筑工程实行质量保修制度。"
@[legal_model] def art62p1r0Model : LegalModel (List NormVerifyClause) :=
  art62p1r0Text.literalModel "第62条抽取规范 i_90[0]：建筑工程实行质量保修制度。" "仅核对第62条第1款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart62p1r0]
@[legal_model] def art62p1r0Mapping : LegalModel.EnumerationMapping art62p1r0Model :=
  art62p1r0Model.mapSingleExplicit "建筑工程实行质量保修制度。" [.nvart62p1r0]
@[norm_projection] def art62p1r0Proj : LegalModel.EnumerationProjection art62p1r0Model :=
  art62p1r0Mapping.statement .other "建筑工程" (decode := art62p1r0Mapping.decodeExact "实行质量保修制度" "建筑工程实行质量保修制度。") (prerequisites := []) (exceptions := [])

@[legal_source] def art62p2r0Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 62, "2"⟩
  quotation := "建筑工程的保修范围应当包括地基基础工程、主体结构工程、屋面防水工程和其他土建工程，以及电气管线、上下水管线的安装工程，供热、供冷系统工程等项目；"
@[legal_model] def art62p2r0Model : LegalModel (List NormVerifyClause) :=
  art62p2r0Text.literalModel "第62条抽取规范 i_91[0]：建筑工程的保修范围应当包括地基基础工程、主体结构工程、屋面防水工程和其他土建工程，以及电气管线、上下水管线的安装工程，供热、供冷系统工程等项目。" "仅核对第62条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart62p2r0]
@[legal_model] def art62p2r0Mapping : LegalModel.EnumerationMapping art62p2r0Model :=
  art62p2r0Model.mapSingleExplicit "建筑工程的保修范围应当包括地基基础工程、主体结构工程、屋面防水工程和其他土建工程，以及电气管线、上下水管线的安装工程，供热、供冷系统工程等项目；" [.nvart62p2r0]
@[norm_projection] def art62p2r0Proj : LegalModel.EnumerationProjection art62p2r0Model :=
  art62p2r0Mapping.statement .duty "建筑工程的保修范围" (decode := art62p2r0Mapping.decodeExact "应当包括地基基础工程、主体结构工程、屋面防水工程和其他土建工程，以及电气管线、上下水管线的安装工程，供热、供冷系统工程等项目" "建筑工程的保修范围应当包括地基基础工程、主体结构工程、屋面防水工程和其他土建工程，以及电气管线、上下水管线的安装工程，供热、供冷系统工程等项目；") (prerequisites := []) (exceptions := [])

@[legal_source] def art62p2r1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 62, "2"⟩
  quotation := "保修的期限应当按照保证建筑物合理寿命年限内正常使用，维护使用者合法权益的原则确定。"
@[legal_model] def art62p2r1Model : LegalModel (List NormVerifyClause) :=
  art62p2r1Text.literalModel "第62条抽取规范 i_91[1]：保修的期限应当按照保证建筑物合理寿命年限内正常使用，维护使用者合法权益的原则确定。" "仅核对第62条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart62p2r1]
@[legal_model] def art62p2r1Mapping : LegalModel.EnumerationMapping art62p2r1Model :=
  art62p2r1Model.mapSingleExplicit "保修的期限应当按照保证建筑物合理寿命年限内正常使用，维护使用者合法权益的原则确定。" [.nvart62p2r1]
@[norm_projection] def art62p2r1Proj : LegalModel.EnumerationProjection art62p2r1Model :=
  art62p2r1Mapping.statement .procedure "保修的期限" (decode := art62p2r1Mapping.decodeExact "应当按照保证建筑物合理寿命年限内正常使用，维护使用者合法权益的原则确定" "保修的期限应当按照保证建筑物合理寿命年限内正常使用，维护使用者合法权益的原则确定。") (prerequisites := []) (exceptions := [])

@[legal_source] def art62p2r2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 62, "2"⟩
  quotation := "具体的保修范围和最低保修期限由国务院规定。"
@[legal_model] def art62p2r2Model : LegalModel (List NormVerifyClause) :=
  art62p2r2Text.literalModel "第62条抽取规范 i_91[2]：国务院规定具体的保修范围和最低保修期限。" "仅核对第62条第2款该抽取记录的原文映射，不扩张至范围外事实。" [.nvart62p2r2]
@[legal_model] def art62p2r2Mapping : LegalModel.EnumerationMapping art62p2r2Model :=
  art62p2r2Model.mapSingleExplicit "具体的保修范围和最低保修期限由国务院规定。" [.nvart62p2r2]
@[norm_projection] def art62p2r2Proj : LegalModel.EnumerationProjection art62p2r2Model :=
  art62p2r2Mapping.statement .authority "国务院" (decode := art62p2r2Mapping.decodeExact "规定具体的保修范围和最低保修期限" "具体的保修范围和最低保修期限由国务院规定。") (prerequisites := []) (exceptions := [])

end CnLaw.Semantics.Economic.Construction.SafetyAndQuality
