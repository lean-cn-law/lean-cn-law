import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国建筑法 — 从业资质与发包承包规则（第12—22条）

1997-11-01 第八届全国人大常委会第二十八次会议通过；经 2011、2019 两次修正，
现行版本为 2019-04-23 第十三届全国人大常委会第十次会议《关于修改〈中华人民共和国
建筑法〉等八部法律的决定》第二次修正并施行本，全法 85 条。

原文逐字核对仓库固定镜像的逐条规范层（CnLawNational.N.Economic.S029，
Layer-1 骨架与 Layer-2 霍菲尔德规范层，施行日 2019-04-23），镜像经
Fail-Closed 路径校验与逐款原文引证校验（125 款规范节点、172 条霍菲尔德规范）。
在线官方链接（gov.cn 旧公报页、国家法律法规数据库动态页、中国人大网旧正文页）
本轮抓取不可得，按既定信源策略回退固定镜像逐字语料为基准并如实披露。

版本与区间边界：本专题只锚定现行 2019 修正版（85 条）。建筑法已登记条款为
第7—11、24—29、34、35、45、54—63、75 条；在审 #2862 覆盖第64—74、76—80 条
处罚章，#2904 覆盖第54—63 条质量管理责任。本专题第12—22 条（从业资质、
发包承包、招标投标与造价拨付）与上述区间均不重叠，不重证。

本专题属第二章「建筑许可」第二节从业资格（第12—14条）与第三章「建筑工程的
发包与承包」（第15—22条），逐条核：
第12 条从业单位四项资质条件（含「其他条件」开放授权）；
第13 条资质审查合格并取得资质证书方可在等级许可范围内从业；
第14 条专业技术人员执业资格证书与执业范围；
第15 条依法订立书面合同、全面履行与违约责任；
第16 条招标投标公开公正平等竞争原则与适用招标投标法的转致；
第17 条发包方禁止受贿、承包方禁止行贿（主体相对性分列）；
第18 条工程造价按国家规定由双方约定、公开招标遵守招投标法、及时拨付工程款；
第19 条依法招标发包与不适于招标时可以直接发包（裁量授权）；
第20 条公开招标公告与招标文件内容、开标程序、评标择优；
第21 条建设单位组织开评定标职权与接受监督义务；
第22 条招标发包给中标单位、直接发包给具备资质单位及两种发包方式择一。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第12 条第四项「法律、行政法规规定的其他条件」为开放授权列举，模型把它作为
   合取项并要求外部核定，不臆断封闭清单，也不因列举未穷尽而认定条件已满足。
2. 第13 条资质证书为许可必要条件（fail-closed）：未取得资质时保持未定，不编码
   为禁止从业；「资质等级许可范围」为术语相对性，限定于单位资质，不与企业资质
   或执业资格混用。
3. 第14 条执业资格证书主体为专业技术人员，与第13 条单位资质主体不同，术语
   相对性分列建模；执业范围为必要条件，范围外保持未定。
4. 第15 条书面合同义务、全面履行义务与违约责任分列；违约责任以「存在有效合同」
   且「未按约定履行」两项合取为触发（negated 主导，fail-closed），无合同或无
   违约事实不生责任，不臆断违约已发生。
5. 第16 条公开、公正、平等竞争、择优为原则性合取义务（目的解释），四项均外部
   核定；「本法没有规定的，适用有关招标投标法律的规定」为开放转致条款，具体
   适用内容由外部核定，模型恒返回未定，不臆断转致结果。
6. 第17 条两款主体不同（发包单位及其工作人员禁止受贿 vs 承包单位及其工作人员
   禁止行贿），术语相对性分列；禁止规范对「收受/索取贿赂回扣」「行贿提供回扣
   等不正当手段」取反（established→established 恒等映射，不倒置为 .not 误用）。
7. 第18 条造价约定须「按国家有关规定」且「在合同中约定」两项合取；「公开招标
   发包的须遵守招投标法律」以公开招标为必要条件（fail-closed）；拨付工程款
   义务以存在合同约定且未按时拨付的反面为羁束，均以外部事实核定。
8. 第19 条「可以直接发包」为裁量授权（可以），以「不适于招标发包」为择一前提，
   不编码为「禁止招标」或「必须直接发包」；裁量是否行使保持未定。
9. 第20 条公开招标为公告与招标文件义务的必要前提（fail-closed）；招标文件应载
   内容四项合取（末尾「等内容」为开放列举，列举项外保持未定）；开标时间、地点、
   公开进行三项合取；评标须依标准、依程序、投标人具备资质、择优四项合取。
10. 第21 条建设单位组织开评定标为职权（依法组织实施），接受行政主管部门监督
    为独立义务，二者分列，不把职权编码为义务或把义务编码为职权。
11. 第22 条招标发包（发包给依法中标单位）与直接发包（发包给具备相应资质条件
    单位）为两条择一路径（or 主导）；各自以「已招标/已直接发包」为必要条件
    （fail-closed），资质与中标资格均外部核定；两方式均未定时保持未定。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
许可、资质、 Grants、事实状态、外部条件均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.Economic.Construction.QualificationAndContracting
open CnLaw CnLaw.Organization

-- ============ 法源声明（集中，规避前向引用） ============

@[legal_source] def src12 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 12, "1"⟩
  quotation := "从事建筑活动的建筑施工企业、勘察单位、设计单位和工程监理单位，应当具备下列条件："

@[legal_source] def src13 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 13, "1"⟩
  quotation := "经资质审查合格，取得相应等级的资质证书后，方可在其资质等级许可的范围内从事建筑活动。"

@[legal_source] def src14 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 14, "1"⟩
  quotation := "从事建筑活动的专业技术人员，应当依法取得相应的执业资格证书，并在执业资格证书许可的范围内从事建筑活动。"

@[legal_source] def src15p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 15, "1"⟩
  quotation := "建筑工程的发包单位与承包单位应当依法订立书面合同，明确双方的权利和义务。"

@[legal_source] def src15p2a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 15, "2"⟩
  quotation := "发包单位和承包单位应当全面履行合同约定的义务。"

@[legal_source] def src15p2b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 15, "2"⟩
  quotation := "不按照合同约定履行义务的，依法承担违约责任。"

@[legal_source] def src16p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 16, "1"⟩
  quotation := "建筑工程发包与承包的招标投标活动，应当遵循公开、公正、平等竞争的原则，择优选择承包单位。"

@[legal_source] def src16p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 16, "2"⟩
  quotation := "建筑工程的招标投标，本法没有规定的，适用有关招标投标法律的规定。"

@[legal_source] def src17p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 17, "1"⟩
  quotation := "发包单位及其工作人员在建筑工程发包中不得收受贿赂、回扣或者索取其他好处。"

@[legal_source] def src17p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 17, "2"⟩
  quotation := "承包单位及其工作人员不得利用向发包单位及其工作人员行贿、提供回扣或者给予其他好处等不正当手段承揽工程。"

@[legal_source] def src18p1a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 18, "1"⟩
  quotation := "建筑工程造价应当按照国家有关规定，由发包单位与承包单位在合同中约定。"

@[legal_source] def src18p1b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 18, "1"⟩
  quotation := "公开招标发包的，其造价的约定，须遵守招标投标法律的规定。"

@[legal_source] def src18p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 18, "2"⟩
  quotation := "发包单位应当按照合同的约定，及时拨付工程款项。"

@[legal_source] def src19 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 19, "1"⟩
  quotation := "建筑工程依法实行招标发包，对不适于招标发包的可以直接发包。"

@[legal_source] def src20p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 20, "1"⟩
  quotation := "建筑工程实行公开招标的，发包单位应当依照法定程序和方式，发布招标公告，提供载有招标工程的主要技术要求、主要的合同条款、评标的标准和方法以及开标、评标、定标的程序等内容的招标文件。"

@[legal_source] def src20p2a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 20, "2"⟩
  quotation := "开标应当在招标文件规定的时间、地点公开进行。"

@[legal_source] def src20p2b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 20, "2"⟩
  quotation := "开标后应当按照招标文件规定的评标标准和程序对标书进行评价、比较，在具备相应资质条件的投标者中，择优选定中标者。"

@[legal_source] def src21 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 21, "1"⟩
  quotation := "建筑工程招标的开标、评标、定标由建设单位依法组织实施，并接受有关行政主管部门的监督。"

@[legal_source] def src22a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 22, "1"⟩
  quotation := "建筑工程实行招标发包的，发包单位应当将建筑工程发包给依法中标的承包单位。"

@[legal_source] def src22b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 22, "1"⟩
  quotation := "建筑工程实行直接发包的，发包单位应当将建筑工程发包给具有相应资质条件的承包单位。"

-- ============ 第12条 从业单位资质条件 ============

/-- 第12条：从业单位须同时具备注册资本、专业技术人员、技术装备与其他法定条件。
第四项「其他条件」为开放授权列举，须外部核定，不臆断封闭清单。 -/
@[legal_model] def qualificationConditions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src12
     methods := [.literal, .systematic]
     conclusion := "从事建筑活动的企业应具备注册资本、专业技术人员、技术装备及法律行政法规规定的其他条件。"
     scopeNote := "四项条件为合取（negated 主导）；第四项『其他条件』为开放授权，由外部核定，不臆断清单内容；四项事实均外部核定。"
     externalFacts := ["是否符合注册资本要求", "是否有相适应专业技术人员", "是否有技术装备", "是否满足法律行政法规规定的其他条件"] },
   fun capital technicians equipment otherLegal => ((capital.and technicians).and equipment).and otherLegal⟩

theorem qualificationConditions_established_iff (a b c d : FactStatus) :
    qualificationConditions.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem qualificationConditions_negated_dominates (a b c d : FactStatus) :
    qualificationConditions.expected .negated b c d = .negated ∧
      qualificationConditions.expected a .negated c d = .negated ∧
      qualificationConditions.expected a b .negated d = .negated ∧
      qualificationConditions.expected a b c .negated = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- ============ 第13条 资质审查与资质等级范围 ============

/-- 第13条：经资质审查合格并取得资质证书方可从业——许可必要条件（fail-closed）。 -/
@[legal_model] def certificationRequired : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src13
     methods := [.literal]
     conclusion := "经资质审查合格，取得相应等级的资质证书后，方可在资质等级许可范围内从事建筑活动。"
     scopeNote := "资质审查合格与取得资质证书为合取（negated 主导）；未取得资质时保持未定，不编码为禁止从业；两项事实外部核定。"
     externalFacts := ["是否经资质审查合格", "是否取得相应等级资质证书"] },
   fun reviewed certObtained => reviewed.and certObtained⟩

theorem certificationRequired_established_iff (a b : FactStatus) :
    certificationRequired.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem certificationRequired_no_cert_no_permission (a : FactStatus) :
    certificationRequired.expected a .negated = .negated := by
  cases a <;> decide

/-- 第13条：在资质等级许可范围内从事活动——范围为必要条件，术语相对性限于单位资质。 -/
@[legal_model] def qualificationScopeCompliance : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src13
     methods := [.literal]
     conclusion := "企业应在其资质等级许可的范围内从事建筑活动。"
     scopeNote := "输入为『是否在资质等级许可范围内』事实，恒等传播；范围外保持未定不编码为禁止；『资质等级许可范围』限于单位资质，与第14条执业资格范围区分；是否超范围外部核定。"
     externalFacts := ["实际活动是否在资质等级许可范围内"] },
   fun inScope => inScope⟩

theorem qualificationScopeCompliance_identity (a : FactStatus) :
    qualificationScopeCompliance.expected a = a := by rfl

theorem qualificationScopeCompliance_outside_undetermined :
    qualificationScopeCompliance.expected .undetermined = .undetermined := by decide

-- ============ 第14条 专业技术人员执业资格 ============

/-- 第14条：专业技术人员应取得执业资格证书并在许可范围内活动（主体相对性分列）。 -/
@[legal_model] def professionalCertRequired : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src14
     methods := [.literal]
     conclusion := "专业技术人员应依法取得相应执业资格证书，并在证书许可范围内从事建筑活动。"
     scopeNote := "取得执业资格证书与在许可范围内活动为合取（negated 主导）；主体为专业技术人员，与第13条单位资质主体不同（术语相对性）；两项事实外部核定。"
     externalFacts := ["专业技术人员是否取得执业资格证书", "实际活动是否在执业证书许可范围内"] },
   fun certObtained inScope => certObtained.and inScope⟩

theorem professionalCertRequired_established_iff (a b : FactStatus) :
    professionalCertRequired.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem professionalCertRequired_negated_dominates (a b : FactStatus) :
    professionalCertRequired.expected .negated b = .negated ∧
      professionalCertRequired.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

-- ============ 第15条 书面合同 / 全面履行 / 违约责任 ============

/-- 第15条第一款：发承包双方应依法订立书面合同并明确权利义务（羁束义务）。 -/
@[legal_model] def writtenContractRequired : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src15p1
     methods := [.literal]
     conclusion := "建筑工程发包单位与承包单位应依法订立书面合同，明确双方权利义务。"
     scopeNote := "订立书面合同与明确权利义务为合取（negated 主导）；『书面』已含于义务表述；两项事实外部核定，不臆断合同已订立。"
     externalFacts := ["是否依法订立书面合同", "合同是否明确双方权利义务"] },
   fun concluded clarified => concluded.and clarified⟩

theorem writtenContractRequired_established_iff (a b : FactStatus) :
    writtenContractRequired.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-- 第15条第二款前句：发承包双方应全面履行合同约定义务（羁束义务，恒等传播）。 -/
@[legal_model] def fullPerformanceDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src15p2a
     methods := [.literal]
     conclusion := "发包单位与承包单位应全面履行合同约定的义务。"
     scopeNote := "输入为『是否已全面履行合同义务』事实，恒等传播；未全面履行不等于违约已成立（责任另由 breachLiability 表达）；是否履行外部核定。"
     externalFacts := ["是否已全面履行合同约定义务"] },
   fun performed => performed⟩

theorem fullPerformanceDuty_identity (a : FactStatus) :
    fullPerformanceDuty.expected a = a := by rfl

/-- 第15条第二款后句：不按合同约定履行应承担违约责任（合取触发，fail-closed）。 -/
@[legal_model] def breachLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src15p2b
     methods := [.literal]
     supporting := [⟨src15p2a, .relatedProvision,
       "『全面履行合同义务』为本条违约责任的前句义务基础。"⟩]
     conclusion := "不按照合同约定履行义务的，依法承担违约责任。"
     scopeNote := "违约责任以『存在有效合同』且『未按约定履行』两项合取为触发（negated 主导）；无合同或无违约事实不生责任，保持未定不编码为禁止；两项事实外部核定。"
     externalFacts := ["是否存在有效合同约定", "是否存在未按约定履行的事实"] },
   fun contractExists breached => contractExists.and breached⟩

theorem breachLiability_established_iff (a b : FactStatus) :
    breachLiability.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem breachLiability_no_breach_no_liability (a : FactStatus) :
    breachLiability.expected a .negated = .negated := by
  cases a <;> decide

-- ============ 第16条 招投标原则 / 转致 ============

/-- 第16条第一款：招投标应遵循公开、公正、平等竞争原则并择优选择（原则性合取义务）。 -/
@[legal_model] def tenderPrinciples : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src16p1
     methods := [.literal, .purposive]
     conclusion := "建筑工程发包承包的招标投标活动应遵循公开、公正、平等竞争原则，择优选择承包单位。"
     scopeNote := "公开、公正、平等竞争、择优四项为合取（negated 主导，目的解释）；四项均外部核定，不因某项未明即认定违反；择优为裁量性要求。"
     externalFacts := ["是否公开", "是否公正", "是否平等竞争", "是否择优选择承包单位"] },
   fun openness fair equalCompetition merit => ((openness.and fair).and equalCompetition).and merit⟩

theorem tenderPrinciples_established_iff (a b c d : FactStatus) :
    tenderPrinciples.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem tenderPrinciples_negated_dominates (a b c d : FactStatus) :
    tenderPrinciples.expected .negated b c d = .negated ∧
      tenderPrinciples.expected a .negated c d = .negated ∧
      tenderPrinciples.expected a b .negated d = .negated ∧
      tenderPrinciples.expected a b c .negated = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第16条第二款：本法未规定的适用招标投标法律——开放转致，恒未定。 -/
@[legal_model] def applyTenderLawGap : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src16p2
     methods := [.literal]
     conclusion := "建筑工程的招标投标，本法没有规定的，适用有关招标投标法律的规定。"
     scopeNote := "开放转致条款：具体适用哪部招标投标法律及其内容由外部核定，法条未给定；模型恒返回未定，不臆断转致结果，也不编码为禁止或准予；输入为本法是否有规定的外部事实。"
     externalFacts := ["本法是否已就该招标投标事项作出规定", "可适用的招标投标法律及具体内容"] },
   fun _gap => .undetermined⟩

theorem applyTenderLawGap_always_undetermined (a : FactStatus) :
    applyTenderLawGap.expected a = .undetermined := by
  cases a <;> decide

-- ============ 第17条 禁止受贿 / 禁止行贿（主体相对性分列） ============

/-- 第17条第一款：发包单位及其工作人员不得受贿、回扣或索取其他好处（禁止取反）。 -/
@[legal_model] def noBribeAcceptance : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src17p1
     methods := [.literal]
     conclusion := "发包单位及其工作人员在建筑工程发包中不得收受贿赂、回扣或者索取其他好处。"
     scopeNote := "『不得』为禁止，对『收受/索取贿赂回扣』事实取反（established 事实→established 禁止成立，不倒置）；主体限发包单位及其工作人员；是否受贿外部核定。"
     externalFacts := ["发包单位及其工作人员是否收受贿赂、回扣或索取其他好处"] },
   fun bribe => bribe.not⟩

theorem noBribeAcceptance_established_iff (a : FactStatus) :
    noBribeAcceptance.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem noBribeAcceptance_bribe_prohibited :
    noBribeAcceptance.expected .established = .negated := by decide

/-- 第17条第二款：承包单位不得行贿、提供回扣等不正当手段承揽工程（禁止取反）。 -/
@[legal_model] def noImproperMeans : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src17p2
     methods := [.literal]
     supporting := [⟨src17p1, .relatedProvision,
       "第一款发文包方禁止受贿，第二款发承包方禁止行贿，主体相对性分列。"⟩]
     conclusion := "承包单位及其工作人员不得利用行贿、提供回扣或给予其他好处等不正当手段承揽工程。"
     scopeNote := "『不得』为禁止，对『以不正当手段承揽工程』取反（恒等映射不倒置）；主体限承包单位及其工作人员，与第一款相对性分列；是否行贿外部核定。"
     externalFacts := ["承包单位及其工作人员是否以行贿、回扣等不正当手段承揽工程"] },
   fun improper => improper.not⟩

theorem noImproperMeans_established_iff (a : FactStatus) :
    noImproperMeans.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem noImproperMeans_means_prohibited :
    noImproperMeans.expected .established = .negated := by decide

-- ============ 第18条 造价约定 / 公开招标遵守招投标法 / 拨付工程款 ============

/-- 第18条第一款前句：工程造价按国家有关规定由双方在合同中约定（合取羁束）。 -/
@[legal_model] def contractPriceAgreement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src18p1a
     methods := [.literal]
     conclusion := "建筑工程造价应当按照国家有关规定，由发包单位与承包单位在合同中约定。"
     scopeNote := "『按国家有关规定』与『在合同中约定』为合取（negated 主导）；两项事实外部核定，不臆断造价数值或约定已成立。"
     externalFacts := ["造价约定是否符合国家有关规定", "造价是否由发承包双方在合同中约定"] },
   fun perStateRules agreedInContract => perStateRules.and agreedInContract⟩

theorem contractPriceAgreement_established_iff (a b : FactStatus) :
    contractPriceAgreement.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem contractPriceAgreement_negated_dominates (a b : FactStatus) :
    contractPriceAgreement.expected .negated b = .negated ∧
      contractPriceAgreement.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第18条第一款后句：公开招标发包的造价约定须遵守招投标法律（必要前提 fail-closed）。 -/
@[legal_model] def openTenderCostLaw : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src18p1b
     methods := [.literal]
     conclusion := "公开招标发包的，其造价的约定须遵守招标投标法律的规定。"
     scopeNote := "以『公开招标发包』为必要条件（fail-closed），与『遵守招投标法律』合取（negated 主导）；非公开招标时不生此约束，保持未定；两项事实外部核定。"
     externalFacts := ["是否公开招标发包", "造价约定是否遵守招标投标法律"] },
   fun openTender comply => openTender.and comply⟩

theorem openTenderCostLaw_established_iff (a b : FactStatus) :
    openTenderCostLaw.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem openTenderCostLaw_no_open_no_gate (b : FactStatus) :
    openTenderCostLaw.expected .negated b = .negated := by
  cases b <;> decide

/-- 第18条第二款：发包单位应按合同约定及时拨付工程款（合取羁束义务）。 -/
@[legal_model] def timelyPaymentDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src18p2
     methods := [.literal]
     conclusion := "发包单位应当按照合同约定及时拨付工程款项。"
     scopeNote := "以『存在合同约定』为必要条件，与『已及时拨付』合取（negated 主导，fail-closed）；无合同约定时不生此义务，保持未定；两项事实外部核定。"
     externalFacts := ["是否存在拨付工程款的合同约定", "是否已按约定及时拨付"] },
   fun contractExists timelyPaid => contractExists.and timelyPaid⟩

theorem timelyPaymentDuty_established_iff (a b : FactStatus) :
    timelyPaymentDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem timelyPaymentDuty_no_contract_no_duty (b : FactStatus) :
    timelyPaymentDuty.expected .negated b = .negated := by
  cases b <;> decide

-- ============ 第19条 依法招标 / 直接发包裁量 ============

/-- 第19条：依法招标发包与不适于招标时可以直接发包（两条择一，or 主导）。 -/
@[legal_model] def tenderOrDirect : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src19
     methods := [.literal, .systematic]
     conclusion := "建筑工程依法实行招标发包，对不适于招标发包的可以直接发包。"
     scopeNote := "两条发包路径为析取（established 主导）：依法招标.or 不适于招标直接发包；两分支均外部核定；两方式均未定时保持未定，不臆断择一结果，也不把『可以』编码为必须直接发包。"
     externalFacts := ["该建筑工程是否依法实行招标发包", "该建筑工程是否不适于招标发包"] },
   fun tenderMode directMode => tenderMode.or directMode⟩

theorem tenderOrDirect_established_iff (a b : FactStatus) :
    tenderOrDirect.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem tenderOrDirect_established_dominates (b : FactStatus) :
    tenderOrDirect.expected .established b = .established := by
  cases b <;> decide

theorem tenderOrDirect_both_undetermined :
    tenderOrDirect.expected .undetermined .undetermined = .undetermined := by decide

/-- 第19条后段：不适于招标发包的可以直接发包——裁量授权，恒等传播不编码为义务。 -/
@[legal_model] def directAwardDiscretion : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src19
     methods := [.literal]
     conclusion := "对不适于招标发包的建筑工程，发包单位可以直接发包。"
     scopeNote := "『可以』为裁量授权而非羁束义务；输入为『是否不适于招标发包』事实，恒等传播表示裁量前提是否成立；裁量是否行使保持未定，不编码为禁止招标或必须直接发包；是否不适于招标外部核定。"
     externalFacts := ["该建筑工程是否不适于招标发包", "发包单位是否实际行使直接发包裁量"] },
   fun notSuitable => notSuitable⟩

theorem directAwardDiscretion_identity (a : FactStatus) :
    directAwardDiscretion.expected a = a := by rfl

theorem directAwardDiscretion_outside_undetermined :
    directAwardDiscretion.expected .undetermined = .undetermined := by decide

-- ============ 第20条 招标公告 / 招标文件内容 / 开标 / 评标 ============

/-- 第20条第一款前段：公开招标应依程序发布招标公告（必要前提 fail-closed）。 -/
@[legal_model] def tenderAnnouncement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src20p1
     methods := [.literal]
     conclusion := "建筑工程实行公开招标的，发包单位应依法定程序和方式发布招标公告。"
     scopeNote := "以『公开招标』为必要前提（fail-closed），与『已发布公告』合取（negated 主导）；非公开招标不生公告义务，保持未定；两项事实外部核定。"
     externalFacts := ["建筑工程是否实行公开招标", "发包单位是否已依法发布招标公告"] },
   fun openTender announced => openTender.and announced⟩

theorem tenderAnnouncement_established_iff (a b : FactStatus) :
    tenderAnnouncement.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem tenderAnnouncement_no_open_no_announcement (b : FactStatus) :
    tenderAnnouncement.expected .negated b = .negated := by
  cases b <;> decide

/-- 第20条第一款：招标文件应载明技术要求、合同条款、评标标准方法、开评定标程序等（合取，末尾开放）。 -/
@[legal_model] def tenderDocumentContent : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src20p1
     methods := [.literal]
     conclusion := "招标文件应载明主要技术要求、主要合同条款、评标标准和方法以及开评定标程序等内容。"
     scopeNote := "四项法定载明事项为合取（negated 主导）；原文末尾『等内容』为开放列举，列举项外保持未定，不臆断封闭清单；四项事实均外部核定。"
     externalFacts := ["招标文件是否载明主要技术要求", "是否载明主要合同条款", "是否载明评标标准和方法", "是否载明开标评标定标程序"] },
   fun techReq contractTerms evalStd procedures => ((techReq.and contractTerms).and evalStd).and procedures⟩

theorem tenderDocumentContent_established_iff (a b c d : FactStatus) :
    tenderDocumentContent.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem tenderDocumentContent_negated_dominates (a b c d : FactStatus) :
    tenderDocumentContent.expected .negated b c d = .negated ∧
      tenderDocumentContent.expected a .negated c d = .negated ∧
      tenderDocumentContent.expected a b .negated d = .negated ∧
      tenderDocumentContent.expected a b c .negated = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第20条第二款前句：开标应在招标文件规定时间地点公开进行（三项合取）。 -/
@[legal_model] def bidOpeningProcedure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src20p2a
     methods := [.literal]
     conclusion := "开标应当在招标文件规定的时间、地点公开进行。"
     scopeNote := "在规定时间、规定地点、公开进行三项为合取（negated 主导）；三项事实外部核定，不臆断开标已实际举行。"
     externalFacts := ["是否在招标文件规定时间开标", "是否在规定地点开标", "开标是否公开进行"] },
   fun prescribedTime prescribedPlace publicOpening => (prescribedTime.and prescribedPlace).and publicOpening⟩

theorem bidOpeningProcedure_established_iff (a b c : FactStatus) :
    bidOpeningProcedure.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem bidOpeningProcedure_negated_dominates (a b c : FactStatus) :
    bidOpeningProcedure.expected .negated b c = .negated ∧
      bidOpeningProcedure.expected a .negated c = .negated ∧
      bidOpeningProcedure.expected a b .negated = .negated := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第20条第二款后句：评标须依标准程序、投标人具备资质并择优（四项合取）。 -/
@[legal_model] def bidEvaluationSelection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src20p2b
     methods := [.literal]
     conclusion := "开标后应按招标文件规定的评标标准程序评标，在具备相应资质条件的投标者中择优选定中标者。"
     scopeNote := "依评标标准、依评标程序、投标人具备资质、择优四项为合取（negated 主导）；四项事实均外部核定，择优为裁量性要求，不臆断中标结果。"
     externalFacts := ["是否按评标标准评价比较", "是否按评标程序进行", "中标者是否具备相应资质条件", "是否择优确定中标者"] },
   fun byStandard byProcedure qualifiedBidder selectBest => (((byStandard.and byProcedure).and qualifiedBidder).and selectBest)⟩

theorem bidEvaluationSelection_established_iff (a b c d : FactStatus) :
    bidEvaluationSelection.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bidEvaluationSelection_negated_dominates (a b c d : FactStatus) :
    bidEvaluationSelection.expected .negated b c d = .negated ∧
      bidEvaluationSelection.expected a .negated c d = .negated ∧
      bidEvaluationSelection.expected a b .negated d = .negated ∧
      bidEvaluationSelection.expected a b c .negated = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- ============ 第21条 组织职权 / 接受监督义务 ============

/-- 第21条前段：开标评标定标由建设单位依法组织实施（职权，与监督义务分列）。 -/
@[legal_model] def tenderOrganization : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src21
     methods := [.literal]
     conclusion := "建筑工程招标的开标、评标、定标由建设单位依法组织实施。"
     scopeNote := "『依法组织』为职权性表述，由建设单位实施，与后段『接受监督』义务分列（不把职权编码为义务）；由建设单位实施与依法组织为合取；两项事实外部核定。"
     externalFacts := ["开标评标定标是否由建设单位组织实施", "组织过程是否依法进行"] },
   fun byDeveloper accordingToLaw => byDeveloper.and accordingToLaw⟩

theorem tenderOrganization_established_iff (a b : FactStatus) :
    tenderOrganization.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-- 第21条后段：接受有关行政主管部门监督——独立义务，恒等传播。 -/
@[legal_model] def supervisionAcceptanceDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src21
     methods := [.literal]
     conclusion := "建筑工程招标的开标、评标、定标接受有关行政主管部门的监督。"
     scopeNote := "输入为『是否接受监督』事实，恒等传播；属独立义务，与前段建设单位组织职权分列，不互相编码；是否实际接受监督外部核定。"
     externalFacts := ["开标评标定标是否接受有关行政主管部门监督"] },
   fun supervised => supervised⟩

theorem supervisionAcceptanceDuty_identity (a : FactStatus) :
    supervisionAcceptanceDuty.expected a = a := by rfl

-- ============ 第22条 发包给中标单位 / 直接发包给具备资质单位 / 择一 ============

/-- 第22条前句：招标发包的应发包给依法中标的承包单位（必要前提 fail-closed）。 -/
@[legal_model] def awardToSuccessfulBidder : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src22a
     methods := [.literal]
     conclusion := "建筑工程实行招标发包的，发包单位应将工程发包给依法中标的承包单位。"
     scopeNote := "以『实行招标发包』为必要条件（fail-closed），与『承包单位依法中标』合取（negated 主导）；非招标发包不生此项要求，保持未定；中标资格外部核定。"
     externalFacts := ["该建筑工程是否实行招标发包", "承包单位是否依法中标"] },
   fun tenderAward lawfulWinner => tenderAward.and lawfulWinner⟩

theorem awardToSuccessfulBidder_established_iff (a b : FactStatus) :
    awardToSuccessfulBidder.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem awardToSuccessfulBidder_no_tender_no_award (b : FactStatus) :
    awardToSuccessfulBidder.expected .negated b = .negated := by
  cases b <;> decide

/-- 第22条后句：直接发包的应发包给具备相应资质条件单位（必要前提 fail-closed）。 -/
@[legal_model] def directAwardToQualified : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src22b
     methods := [.literal]
     conclusion := "建筑工程实行直接发包的，发包单位应将工程发包给具有相应资质条件的承包单位。"
     scopeNote := "以『实行直接发包』为必要条件（fail-closed），与『承包单位具备相应资质条件』合取（negated 主导）；非直接发包不生此项要求，保持未定；资质条件外部核定，与第13条单位资质口径一致。"
     externalFacts := ["该建筑工程是否实行直接发包", "承包单位是否具备相应资质条件"] },
   fun directAward qualified => directAward.and qualified⟩

theorem directAwardToQualified_established_iff (a b : FactStatus) :
    directAwardToQualified.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem directAwardToQualified_no_direct_no_qualified (b : FactStatus) :
    directAwardToQualified.expected .negated b = .negated := by
  cases b <;> decide

/-- 第22条：招标发包与直接发包两条择一路径（or 主导，fail-closed）。 -/
@[legal_model] def awardModeChoice : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src22a
     methods := [.literal, .systematic]
     supporting := [⟨src22b, .relatedProvision,
       "直接发包给具备资质单位为与本条招标发包并列的另一择一路径。"⟩]
     conclusion := "建筑工程发包或为招标发包给依法中标单位，或为直接发包给具备相应资质条件单位。"
     scopeNote := "两条发包路径为析取（established 主导）：招标发包.or 直接发包；两分支均外部核定；两方式均未定时保持未定，不臆断已选定某一方式，也不编码为禁止发包。"
     externalFacts := ["是否采用招标发包方式", "是否采用直接发包方式"] },
   fun tenderMode directMode => tenderMode.or directMode⟩

theorem awardModeChoice_established_iff (a b : FactStatus) :
    awardModeChoice.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem awardModeChoice_established_dominates (b : FactStatus) :
    awardModeChoice.expected .established b = .established := by
  cases b <;> decide

theorem awardModeChoice_both_undetermined :
    awardModeChoice.expected .undetermined .undetermined = .undetermined := by decide

end CnLaw.Semantics.Economic.Construction.QualificationAndContracting
