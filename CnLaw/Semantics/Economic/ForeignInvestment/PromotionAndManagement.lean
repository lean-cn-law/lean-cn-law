import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国外商投资法 — 投资促进与管理基础（第5—14条）

2019-03-15 第十三届全国人民代表大会第二次会议通过；自 2020-01-01 起施行，
《中外合资经营企业法》《外资企业法》《中外合作经营企业法》同时废止。现行全法 42 条。

本专题为外商投资法第一章「总则」后半与第二章「投资促进」第5—14条，共十条：
第5条依法保护投资权益；第6条遵守法律与不得危害国家安全、社会公共利益；
第7条商务/投资主管部门职责分工；第8条职工工会权与企业提供条件义务；
第9条平等适用国家支持企业发展政策；第10条征求意见与规范性文件及时公布；
第11条外商投资服务体系；第12条多边双边投资促进合作机制；
第13条特殊经济区域与试验性政策措施；第14条鼓励引导投资与依法享受优惠待遇。

官方全文经国家市场监督管理总局法规库（samr.gov.cn，2019-03-15 主席令全文）逐字核对，
与仓库固定镜像 CnLawNational.N.Economic.S055（Layer-1 骨架 42 条与 Layer-2 霍菲尔德规范层
65 款/80 规范，施行日 2020-01-01，锚点 lexifina/china-law@8cfb75cf）逐字一致。
镜像中 s_5—s_14 对应 i_10—i_21，本专题十条引文均取自该镜像逐字子串。

版本陷阱提示：第5—14条自 2019 制定、2020 施行以来本法未经修正，条号无位移。
第4条准入前国民待遇加负面清单、第15/16条标准与政府采购、第20/25/26条征收征用与
政策承诺合同、第21条资金汇入汇出、第22条知识产权与技术转让、第23/39条商业秘密、
第34条信息报告、第35条安全审查、第36条违规处置、第42条过渡期已有其他专题覆盖，
本专题不重证、不重复登记。

三层查重：远程 482 个登记分片中 cn_05_055 仅登记第4/20/25/26/28/34/35/36/42条；
已合并 PR（准入到行政救济专题）覆盖第4/20/25/26/34/35/36/42条；在审 PR 2887
（平等参与、资金汇兑与技术信息保护）覆盖第15/16/21/22/23/39条——均不触及第5—14条。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第5条「依法保护」为保护义务/权利确认框架，恒等映射表达保护成立随外部核定，
   不臆断具体权益范围（开放概念，范围外未定）。
2. 第6条「应当遵守」为羁束义务、「不得危害国家安全、损害社会公共利益」为禁止规范，
   两者分列：禁止规范以被禁止事实（危害）成立为触发，established→established 恒等映射，
   不误用 .not 倒置导致「无危害反而禁止成立」；守法合取模型以「不危害」（危害取反）
   与「遵守」两项合取，negated 主导、fail-closed。
3. 第7条中央主管部门（国务院商务、投资主管部门及其他部门）与县级以上地方人民政府
   有关部门职责分工为不同主体，按法条分列建模，术语相对性：不共享全局主管部门谓词。
4. 第8条职工依法建立工会组织的权利与企业提供必要活动条件的羁束义务分列对偶，
   权利≠义务，不互相吸收。
5. 第9条「平等适用」为平等待遇权利，恒等映射随外部核定，不臆断「国家支持企业发展」
   政策的具体内容（开放列举，范围外未定）。
6. 第10条征求意见义务与规范性文件及时公布义务分列，均为羁束义务；「及时」为需
   外部核定的开放期限概念，不臆断具体天数。
7. 第13条「设立特殊经济区域，或者在部分地区实行外商投资试验性政策措施」为择一
   or 主导；「根据需要」为裁量授权门控（外部核定需要事实），不编码为羁束义务；
   需要事实 negated 则不触发（fail-closed）。
8. 第14条「鼓励和引导」为倡导性政策（非义务，恒等映射）；「可以依照法律、行政法规
   或者国务院的规定享受优惠待遇」为裁量授权许可，以「依法有规定」为必要条件门控
   （fail-closed），不编码为自动授予，也不臆断优惠内容。

三值语义一律复用 Organization.FactStatus 强克莱尼：negated 主导 and、established 主导
or、not 保持 undetermined；范围外返回未定（undetermined），不得编码为禁止或义务否定。
权益范围、危害事实、主管机关身份、工会活动、政策范围、及时性、需要事实、优惠依据与
授予等事实均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.Economic.ForeignInvestment.PromotionAndManagement
open CnLaw CnLaw.Organization

-- ============ 第5条 依法保护投资权益 ============

@[legal_source] def srcArt5 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 5, "1"⟩
  quotation := "国家依法保护外国投资者在中国境内的投资、收益和其他合法权益。"

/-- 第5条：国家依法保护投资、收益和其他合法权益（保护义务/权利确认框架，恒等映射）。 -/
@[legal_model] def rightsProtectionDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt5
     methods := [.literal]
     conclusion := "国家依法保护外国投资者在中国境内的投资、收益和其他合法权益。"
     scopeNote := "输入为外部核定的『合法权益受保护』事实状态，恒等映射表达保护义务随外部核定；『其他合法权益』为开放列举，具体权益范围属范围外，保持未定，不臆断。"
     externalFacts := ["外国投资者在中国的投资、收益及其他合法权益是否受法律保护"] },
   fun protection => protection⟩

theorem rightsProtectionDuty_identity (a : FactStatus) :
    rightsProtectionDuty.expected a = a := by rfl

theorem rightsProtectionDuty_undetermined :
    rightsProtectionDuty.expected .undetermined = .undetermined := by decide

-- ============ 第6条 遵守法律与不得危害国安公益 ============

@[legal_source] def srcArt6 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 6, "1"⟩
  quotation := "在中国境内进行投资活动的外国投资者、外商投资企业，应当遵守中国法律法规，不得危害中国国家安全、损害社会公共利益。"

/-- 第6条前段：应当遵守中国法律法规（羁束义务，恒等映射）。 -/
@[legal_model] def complianceDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt6
     methods := [.literal]
     conclusion := "在中国境内进行投资活动的外国投资者、外商投资企业，应当遵守中国法律法规。"
     scopeNote := "『应当』为羁束义务，不编码为裁量授权；输入为外部核定的守法义务成立状态，恒等映射。"
     externalFacts := ["外国投资者、外商投资企业在中国境内投资是否遵守中国法律法规"] },
   fun comply => comply⟩

theorem complianceDuty_identity (a : FactStatus) :
    complianceDuty.expected a = a := by rfl

/-- 第6条后段：不得危害国家安全、损害社会公共利益（禁止规范，恒等映射不倒置）。 -/
@[legal_model] def nationalSecurityHarmProhibited : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt6
     methods := [.literal]
     conclusion := "不得危害中国国家安全、损害社会公共利益。"
     scopeNote := "禁止规范：输入为『危害国家安全或损害社会公共利益』事实，established（有危害）→ 禁止成立（established）；negated（无危害）→ 禁止不成立（negated）；undetermined 保持未定。不用 .not 取反，避免『无危害反而禁止成立』的语义倒置。"
     externalFacts := ["投资活动是否危害中国国家安全或损害社会公共利益"] },
   fun harm => harm⟩

theorem nationalSecurityHarmProhibited_identity (a : FactStatus) :
    nationalSecurityHarmProhibited.expected a = a := by rfl

theorem nationalSecurityHarmProhibited_trigger :
    nationalSecurityHarmProhibited.expected .established = .established := by decide

/-- 第6条合取：守法投资义务 = 遵守法律法规 且 不危害国安公益（negated 主导，fail-closed）。 -/
@[legal_model] def lawfulInvestmentDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt6
     methods := [.literal, .systematic]
     conclusion := "外国投资者、外商投资企业应当遵守中国法律法规，不得危害中国国家安全、损害社会公共利益。"
     scopeNote := "输入一为『遵守法律法规』义务状态，输入二为『危害国安公益』事实；不危害=危害取反。两项合取，negated 主导：任一不成立则不生完整守法义务状态（fail-closed）；危害事实 undetermined 时不危害亦 undetermined，合取保持未定，不臆断为违法也不臆断为合法。"
     externalFacts := ["是否遵守法律法规", "是否危害国家安全或损害社会公共利益"] },
   fun comply harm => comply.and harm.not⟩

theorem lawfulInvestmentDuty_established_iff (a b : FactStatus) :
    lawfulInvestmentDuty.expected a b = .established ↔ a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem lawfulInvestmentDuty_fail_closed (a : FactStatus) :
    lawfulInvestmentDuty.expected .negated a = .negated := by
  cases a <;> decide

theorem lawfulInvestmentDuty_harm_undetermined :
    lawfulInvestmentDuty.expected .established .undetermined = .undetermined := by decide

-- ============ 第7条 主管部门职责分工 ============

@[legal_source] def srcArt7central : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 7, "1"⟩
  quotation := "国务院商务主管部门、投资主管部门按照职责分工，开展外商投资促进、保护和管理工作；国务院其他有关部门在各自职责范围内，负责外商投资促进、保护和管理的相关工作。"

@[legal_source] def srcArt7local : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 7, "2"⟩
  quotation := "县级以上地方人民政府有关部门依照法律法规和本级人民政府确定的职责分工，开展外商投资促进、保护和管理工作。"

/-- 第7条第1款：国务院商务、投资主管部门职责（主体相对性：中央层级）。 -/
@[legal_model] def centralAuthorityDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt7central
     methods := [.literal]
     conclusion := "国务院商务主管部门、投资主管部门按照职责分工开展外商投资促进、保护和管理工作。"
     scopeNote := "输入为外部核定的中央主管部门职责成立状态，恒等映射。术语相对性：本模型仅指国务院层级主管部门，不与第2款地方政府部门共享同一主管部门谓词；具体职责分工由外部核定。"
     externalFacts := ["国务院商务/投资主管部门对特定事项是否有法定职责"] },
   fun duty => duty⟩

theorem centralAuthorityDuty_identity (a : FactStatus) :
    centralAuthorityDuty.expected a = a := by rfl

/-- 第7条第2款：县级以上地方政府有关部门职责（主体相对性：地方层级）。 -/
@[legal_model] def localAuthorityDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt7local
     methods := [.literal]
     conclusion := "县级以上地方人民政府有关部门依照法律法规和本级人民政府确定的职责分工开展外商投资促进、保护和管理工作。"
     scopeNote := "输入为外部核定的地方主管部门职责成立状态，恒等映射。与 centralAuthorityDuty 分列：层级、职责来源（本级政府确定）不同，不共享全局主管部门谓词；具体层级未核定时保持未定。"
     externalFacts := ["特定县级以上地方政府部门对事项是否有法定职责"] },
   fun duty => duty⟩

theorem localAuthorityDuty_identity (a : FactStatus) :
    localAuthorityDuty.expected a = a := by rfl

-- ============ 第8条 工会权与提供条件义务 ============

@[legal_source] def srcArt8union : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 8, "1"⟩
  quotation := "外商投资企业职工依法建立工会组织，开展工会活动，维护职工的合法权益。"

@[legal_source] def srcArt8conditions : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 8, "1"⟩
  quotation := "外商投资企业应当为本企业工会提供必要的活动条件。"

/-- 第8条前段：职工依法建立工会组织的权利（权利确认，恒等映射）。 -/
@[legal_model] def unionRights : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt8union
     methods := [.literal]
     conclusion := "外商投资企业职工依法建立工会组织，开展工会活动，维护职工的合法权益。"
     scopeNote := "输入为外部核定的职工工会权利成立状态，恒等映射；权利确认不等于企业已提供条件，与 unionConditionsDuty 分列对偶。"
     externalFacts := ["外商投资企业职工依法建立工会并开展活动的权利是否成立"] },
   fun right => right⟩

theorem unionRights_identity (a : FactStatus) :
    unionRights.expected a = a := by rfl

/-- 第8条后段：企业应当为工会提供必要活动条件（羁束义务，恒等映射）。 -/
@[legal_model] def unionConditionsDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt8conditions
     methods := [.literal]
     conclusion := "外商投资企业应当为本企业工会提供必要的活动条件。"
     scopeNote := "『应当』为羁束义务，恒等映射随外部核定；『必要的活动条件』为开放概念，具体条件属范围外，不臆断。"
     externalFacts := ["外商投资企业是否为本企业工会提供必要活动条件"] },
   fun duty => duty⟩

theorem unionConditionsDuty_identity (a : FactStatus) :
    unionConditionsDuty.expected a = a := by rfl

-- ============ 第9条 平等适用国家支持企业发展政策 ============

@[legal_source] def srcArt9 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 9, "1"⟩
  quotation := "外商投资企业依法平等适用国家支持企业发展的各项政策。"

/-- 第9条：外商投资企业依法平等适用国家支持企业发展的各项政策（平等待遇权利）。 -/
@[legal_model] def equalPolicyApplication : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt9
     methods := [.literal]
     conclusion := "外商投资企业依法平等适用国家支持企业发展的各项政策。"
     scopeNote := "输入为外部核定的平等适用状态，恒等映射；『国家支持企业发展的各项政策』为开放列举，具体政策内容及是否属于该范围属范围外，保持未定，不臆断政策清单，也不把平等适用编码为自动取得某项优惠。"
     externalFacts := ["某项国家支持企业发展政策是否依法平等适用于外商投资企业"] },
   fun equalApply => equalApply⟩

theorem equalPolicyApplication_identity (a : FactStatus) :
    equalPolicyApplication.expected a = a := by rfl

theorem equalPolicyApplication_undetermined :
    equalPolicyApplication.expected .undetermined = .undetermined := by decide

-- ============ 第10条 征求意见与及时公布 ============

@[legal_source] def srcArt10consult : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 10, "1"⟩
  quotation := "制定与外商投资有关的法律、法规、规章，应当采取适当方式征求外商投资企业的意见和建议。"

@[legal_source] def srcArt10publish : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 10, "2"⟩
  quotation := "与外商投资有关的规范性文件、裁判文书等，应当依法及时公布。"

/-- 第10条第1款：制定相关法规应当征求外商投资企业意见（羁束义务）。 -/
@[legal_model] def consultationDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt10consult
     methods := [.literal]
     conclusion := "制定与外商投资有关的法律、法规、规章，应当采取适当方式征求外商投资企业的意见和建议。"
     scopeNote := "『应当』为羁束义务，恒等映射随外部核定；『适当方式』为开放概念由外部核定，不臆断具体征求程序。"
     externalFacts := ["制定相关法规时是否依法征求了外商投资企业意见"] },
   fun consulted => consulted⟩

theorem consultationDuty_identity (a : FactStatus) :
    consultationDuty.expected a = a := by rfl

/-- 第10条第2款：相关规范性文件应当依法及时公布（羁束义务）。 -/
@[legal_model] def publicationDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt10publish
     methods := [.literal]
     conclusion := "与外商投资有关的规范性文件、裁判文书等，应当依法及时公布。"
     scopeNote := "『应当』为羁束义务，恒等映射随外部核定；『及时』为需外部核定的开放期限概念，不臆断具体天数；『裁判文书等』为开放列举。"
     externalFacts := ["相关规范性文件是否依法及时公布"] },
   fun published => published⟩

theorem publicationDuty_identity (a : FactStatus) :
    publicationDuty.expected a = a := by rfl

-- ============ 第11条 外商投资服务体系 ============

@[legal_source] def srcArt11 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 11, "1"⟩
  quotation := "国家建立健全外商投资服务体系，为外国投资者和外商投资企业提供法律法规、政策措施、投资项目信息等方面的咨询和服务。"

/-- 第11条：国家建立健全外商投资服务体系（服务义务框架，恒等映射）。 -/
@[legal_model] def serviceSystemDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt11
     methods := [.literal]
     conclusion := "国家建立健全外商投资服务体系，提供法律法规、政策措施、投资项目信息等方面的咨询和服务。"
     scopeNote := "输入为外部核定的服务体系建设/服务提供状态，恒等映射；『等方面』为开放列举，具体服务项目属范围外，不臆断。"
     externalFacts := ["外商投资服务体系是否建立并提供相应咨询和服务"] },
   fun service => service⟩

theorem serviceSystemDuty_identity (a : FactStatus) :
    serviceSystemDuty.expected a = a := by rfl

theorem serviceSystemDuty_undetermined :
    serviceSystemDuty.expected .undetermined = .undetermined := by decide

-- ============ 第12条 多边双边投资促进合作机制 ============

@[legal_source] def srcArt12 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 12, "1"⟩
  quotation := "国家与其他国家和地区、国际组织建立多边、双边投资促进合作机制，加强投资领域的国际交流与合作。"

/-- 第12条：国家建立多边、双边投资促进合作机制（义务框架，恒等映射）。 -/
@[legal_model] def cooperationMechanismDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt12
     methods := [.literal]
     conclusion := "国家与其他国家和地区、国际组织建立多边、双边投资促进合作机制。"
     scopeNote := "输入为外部核定的合作机制建立状态，恒等映射；具体合作对象、机制形式属范围外，不臆断；不与具体条约义务混同。"
     externalFacts := ["是否与相关国家或国际组织建立投资促进合作机制"] },
   fun mechanism => mechanism⟩

theorem cooperationMechanismDuty_identity (a : FactStatus) :
    cooperationMechanismDuty.expected a = a := by rfl

-- ============ 第13条 特殊经济区域与试验性政策 ============

@[legal_source] def srcArt13 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 13, "1"⟩
  quotation := "国家根据需要，设立特殊经济区域，或者在部分地区实行外商投资试验性政策措施，促进外商投资，扩大对外开放。"

/-- 第13条：根据需要设立特殊经济区域或实行试验性政策（裁量门控 + 择一 or 主导）。 -/
@[legal_model] def specialZoneOrPilotPolicy : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt13
     methods := [.literal, .systematic]
     conclusion := "国家根据需要，设立特殊经济区域，或者在部分地区实行外商投资试验性政策措施。"
     scopeNote := "输入一为『根据需要』的裁量门控（外部核定的需要事实），输入二为『设立特殊经济区域』，输入三为『实行试验性政策措施』。后两项择一 or 主导（established 主导；两者皆 negated→negated；任一 undetermined 且无 established→undetermined）。『根据需要』为裁量授权，非羁束义务：需要事实 negated 则整体不触发（fail-closed）；需要事实 undetermined 时保持未定。不臆断具体区域或政策内容。"
     assumptions := ["『根据需要』的需要事实由外部核定；裁量授权不等于必须设立。"]
     externalFacts := ["是否存在设立特殊经济区域或试验性政策的需要", "是否设立特殊经济区域", "是否实行试验性政策措施"] },
   fun need zone pilot => need.and (zone.or pilot)⟩

theorem specialZoneOrPilotPolicy_established_iff (a b c : FactStatus) :
    specialZoneOrPilotPolicy.expected a b c = .established ↔
      a = .established ∧ (b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem specialZoneOrPilotPolicy_or_dominates (a b : FactStatus) :
    specialZoneOrPilotPolicy.expected .established a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem specialZoneOrPilotPolicy_need_barred (b c : FactStatus) :
    specialZoneOrPilotPolicy.expected .negated b c = .negated := by
  cases b <;> cases c <;> decide

theorem specialZoneOrPilotPolicy_both_measures_negated :
    specialZoneOrPilotPolicy.expected .established .negated .negated = .negated := by decide

-- ============ 第14条 鼓励引导与依法享受优惠 ============

@[legal_source] def srcArt14encourage : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 14, "1"⟩
  quotation := "国家根据国民经济和社会发展需要，鼓励和引导外国投资者在特定行业、领域、地区投资。"

@[legal_source] def srcArt14preference : LawSource.SourceText where
  provision := ⟨.registered "cn_05_055", "2020-01-01", 14, "1"⟩
  quotation := "外国投资者、外商投资企业可以依照法律、行政法规或者国务院的规定享受优惠待遇。"

/-- 第14条前段：鼓励和引导在特定行业、领域、地区投资（倡导性政策，恒等映射）。 -/
@[legal_model] def encouragementGuidance : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14encourage
     methods := [.literal]
     conclusion := "国家根据国民经济和社会发展需要，鼓励和引导外国投资者在特定行业、领域、地区投资。"
     scopeNote := "『鼓励和引导』为倡导性政策，非羁束义务、非权利授予；恒等映射随外部核定的导向状态；『特定行业、领域、地区』属范围外，不臆断具体目录。"
     externalFacts := ["某行业、领域、地区是否属于国家鼓励和引导外商投资的范围"] },
   fun encourage => encourage⟩

theorem encouragementGuidance_identity (a : FactStatus) :
    encouragementGuidance.expected a = a := by rfl

/-- 第14条后段：可以依照法律、行政法规或国务院规定享受优惠待遇（裁量授权+必要条件门控）。 -/
@[legal_model] def preferentialTreatmentPermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt14preference
     methods := [.literal]
     conclusion := "外国投资者、外商投资企业可以依照法律、行政法规或者国务院的规定享受优惠待遇。"
     scopeNote := "『可以』为裁量授权许可，非自动授予；输入一为『依法有规定』（法律、行政法规或国务院规定）必要条件门控，输入二为外部核定的实际授予状态。两项合取，negated 主导、fail-closed：无法定依据则不生优惠待遇，不臆断；『优惠待遇』具体内容属范围外，不臆断。与 encouragementGuidance 分列：倡导≠优惠请求权。"
     externalFacts := ["是否有法律、行政法规或国务院规定作为优惠依据", "是否依法实际给予优惠待遇"] },
   fun legalBasis granted => legalBasis.and granted⟩

theorem preferentialTreatmentPermission_established_iff (a b : FactStatus) :
    preferentialTreatmentPermission.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem preferentialTreatmentPermission_fail_closed (a : FactStatus) :
    preferentialTreatmentPermission.expected .negated a = .negated := by
  cases a <;> decide

end CnLaw.Semantics.Economic.ForeignInvestment.PromotionAndManagement
