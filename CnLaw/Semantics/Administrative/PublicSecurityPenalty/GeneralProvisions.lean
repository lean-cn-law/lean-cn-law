import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第1至11、24条 · 总则、处罚种类、收缴追缴与矫治教育转致

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
既有登记第12至23、25条（在审专题）与第27条，不重证；
在审的传唤询问专题（第96条起）与条号转致专题不触碰。

本专题只核十二条：第1条立法目的；第2条领导与综合
治理；第3条治安处罚与刑事责任分流；第4条程序适用
分流；第5条地域与船舶航空器适用；第6条处罚原则；
第7条职责与管辖规定；第8条民事责任与不得以治安
处罚代替刑事处罚；第9条调解资格、原则、公安机关调解达成协议
不予处罚、未达成协议处理与和解不予处罚；第10条处罚种类与外国人附加
适用；第11条收缴与所得财物追缴处置；第24条未成年
人矫治教育转致。第12条起责任能力与分则、程序章
不在本专题内。

第3、10、24条引文止于镜像规范层所载分句或列举，
列举情形据镜像条件或定义字段逐项独立入参、不编造
镜像外文字，在范围说明中写明；多款条文引文由镜像
分句片段按原文标点拼接，各分句逐字见镜像规范层。
并列主体、并列行为、并列处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也不
污染无关结论。多项结论依次对应各模型结论与范围
说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.GeneralProvisions
open CnLaw CnLaw.Organization

/-- 2项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 3项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 4项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值合取确证条件，供并列要件门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列主体与行为门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值否定确证条件，供程序分流与无被侵害人处置的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]


@[legal_model] def article1 :
    LegalModel (FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 1, "1"⟩, "为了维护社会治安秩序，保障公共安全，保护公民、法人和其他组织的合法权益，规范和保障公安机关及其人民警察依法履行治安管理职责，根据宪法，制定本法。"⟩
     methods := [.literal]
     conclusion := "根据宪法制定本法，其目的依次为维护社会治安秩序、保障公共安全、保护公民法人和其他组织的合法权益、规范和保障公安机关及其人民警察依法履行治安管理职责。"
     scopeNote := "只核第1条四项立法目的，依次为第一至第四项结论；以根据宪法制定本法为门控入参，目的实现程度与个案适用不在本结论内。"
     externalFacts := ["是否根据宪法制定本法"] },
   fun enacted => ⟨enacted, enacted, enacted, enacted⟩⟩

theorem article1_established :
    (article1.expected .established).firstTrigger = .established ∧ (article1.expected .established).fourthTrigger = .established := by
  decide

theorem article1_gates :
    (article1.expected .undetermined).secondTrigger = .undetermined ∧ (article1.expected .negated).thirdTrigger = .negated := by
  decide

theorem article1_characterization (enacted : FactStatus) :
    ((article1.expected enacted).firstTrigger = .established ↔ enacted = .established) ∧
      ((article1.expected enacted).secondTrigger = .established ↔ enacted = .established) ∧
      ((article1.expected enacted).thirdTrigger = .established ↔ enacted = .established) ∧
      ((article1.expected enacted).fourthTrigger = .established ↔ enacted = .established) := by
  simp [article1]

@[legal_model] def article2 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 2, "1"⟩, "治安管理工作坚持中国共产党的领导，坚持综合治理。各级人民政府应当加强社会治安综合治理，采取有效措施，预防和化解社会矛盾纠纷，增进社会和谐，维护社会稳定。"⟩
     methods := [.literal]
     conclusion := "治安管理工作坚持中国共产党的领导、坚持综合治理；各级人民政府应当加强社会治安综合治理并采取有效措施预防和化解社会矛盾纠纷、增进社会和谐、维护社会稳定。"
     scopeNote := "只核第2条坚持党的领导、坚持综合治理、各级人民政府加强综合治理三项，依次为第一至第三项结论；前两项以治安管理工作为门控、第三项以各级人民政府职责为门控，具体措施不在本结论内。"
     externalFacts := ["是否开展治安管理工作", "各级人民政府是否负有加强社会治安综合治理职责"] },
   fun work governmentDuty => ⟨work, work, governmentDuty⟩⟩

theorem article2_established :
    (article2.expected .established .established).firstTrigger = .established ∧ (article2.expected .established .established).thirdTrigger = .established := by
  decide

theorem article2_gates :
    (article2.expected .undetermined .established).secondTrigger = .undetermined ∧ (article2.expected .established .undetermined).thirdTrigger = .undetermined ∧ (article2.expected .negated .established).firstTrigger = .negated ∧ (article2.expected .negated .established).thirdTrigger = .established := by
  decide

theorem article2_characterization (work : FactStatus) (governmentDuty : FactStatus) :
    ((article2.expected work governmentDuty).firstTrigger = .established ↔ work = .established) ∧
      ((article2.expected work governmentDuty).secondTrigger = .established ↔ work = .established) ∧
      ((article2.expected work governmentDuty).thirdTrigger = .established ↔ governmentDuty = .established) := by
  simp [article2]

@[legal_model] def article3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 3, "1"⟩, "尚不够刑事处罚的，由公安机关依照本法给予治安管理处罚。"⟩
     methods := [.literal]
     conclusion := "扰乱公共秩序、妨害公共安全、侵犯人身权利财产权利、妨害社会管理四类行为之一具有社会危害性且尚不够刑事处罚的，由公安机关依照本法给予治安管理处罚。"
     scopeNote := "只核第3条治安管理处罚触发；四类行为逐项独立入参、任一确立即可，社会危害性与尚不够刑事处罚须同时确立；引文止于镜像规范层所载分句，四类行为据镜像条件字段逐项入参、不编造镜像外文字，行为认定不在本结论内。"
     externalFacts := ["是否扰乱公共秩序", "是否妨害公共安全", "是否侵犯人身权利、财产权利", "是否妨害社会管理", "是否具有社会危害性", "是否尚不够刑事处罚"] },
   fun publicOrder publicSafety rights socialManagement harmful notCriminal => (((publicOrder.or publicSafety).or (rights.or socialManagement)).and harmful).and notCriminal⟩

theorem article3_established :
    article3.expected .established .negated .negated .negated .established .established = .established := by
  decide

theorem article3_gates :
    article3.expected .undetermined .undetermined .undetermined .undetermined .established .established = .undetermined ∧ article3.expected .negated .negated .negated .negated .established .established = .negated ∧ article3.expected .established .negated .negated .negated .established .undetermined = .undetermined ∧ article3.expected .established .undetermined .undetermined .undetermined .established .established = .established := by
  decide

theorem article3_characterization (publicOrder : FactStatus) (publicSafety : FactStatus) (rights : FactStatus) (socialManagement : FactStatus) (harmful : FactStatus) (notCriminal : FactStatus) :
    (article3.expected publicOrder publicSafety rights socialManagement harmful notCriminal = .established ↔ (publicOrder = .established ∨ publicSafety = .established ∨ rights = .established ∨ socialManagement = .established) ∧ harmful = .established ∧ notCriminal = .established) := by
  simp [article3, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc, or_assoc]

@[legal_model] def article3Criminal :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 3, "1"⟩, "依照《中华人民共和国刑法》的规定构成犯罪的，依法追究刑事责任"⟩
     methods := [.literal]
     conclusion := "依照刑法规定构成犯罪的，依法追究刑事责任，不以治安管理处罚替代。"
     scopeNote := "只核第3条构成犯罪依法追究刑事责任触发；引文据镜像规范层例外字段逐字引用，犯罪构成认定不在本结论内。"
     externalFacts := ["是否依照刑法规定构成犯罪"] },
   fun crime => crime⟩

theorem article3Criminal_established :
    article3Criminal.expected .established = .established := by
  decide

theorem article3Criminal_gates :
    article3Criminal.expected .undetermined = .undetermined ∧ article3Criminal.expected .negated = .negated := by
  decide

theorem article3Criminal_characterization (crime : FactStatus) :
    (article3Criminal.expected crime = .established ↔ crime = .established) := by
  simp [article3Criminal]

@[legal_model] def article4 :
    LegalModel (FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 4, "1"⟩, "治安管理处罚的程序，适用本法的规定；本法没有规定的，适用《中华人民共和国行政处罚法》、《中华人民共和国行政强制法》的有关规定。"⟩
     methods := [.literal]
     conclusion := "治安管理处罚程序本法有规定的适用本法；本法没有规定的，适用行政处罚法、行政强制法的有关规定。"
     scopeNote := "只核第4条程序适用分流两项，依次为第一、第二项结论；以本法对该程序是否有规定为唯一门控，本法有无规定未定时两项均未定，具体程序内容不在本结论内。"
     externalFacts := ["本法对该治安管理处罚程序是否有规定"] },
   fun hasProvision => ⟨hasProvision, hasProvision.not⟩⟩

theorem article4_established :
    (article4.expected .established).firstTrigger = .established ∧ (article4.expected .negated).secondTrigger = .established := by
  decide

theorem article4_gates :
    (article4.expected .undetermined).firstTrigger = .undetermined ∧ (article4.expected .undetermined).secondTrigger = .undetermined ∧ (article4.expected .established).secondTrigger = .negated ∧ (article4.expected .negated).firstTrigger = .negated := by
  decide

theorem article4_characterization (hasProvision : FactStatus) :
    ((article4.expected hasProvision).firstTrigger = .established ↔ hasProvision = .established) ∧
      ((article4.expected hasProvision).secondTrigger = .established ↔ hasProvision = .negated) := by
  simp [article4, factStatus_not_established_iff]

@[legal_model] def article5 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 5, "1"⟩, "在中华人民共和国领域内发生的违反治安管理行为，除法律有特别规定的外，适用本法。在中华人民共和国船舶和航空器内发生的违反治安管理行为，除法律有特别规定的外，适用本法。在外国船舶和航空器内发生的违反治安管理行为，依照中华人民共和国缔结或者参加的国际条约，中华人民共和国行使管辖权的，适用本法。"⟩
     methods := [.literal]
     conclusion := "领域内与中国船舶航空器内发生的违反治安管理行为，除法律有特别规定的外适用本法；外国船舶航空器内发生的，依照国际条约中国行使管辖权的适用本法。"
     scopeNote := "只核第5条三款适用本法触发，依次为第一至第三项结论；发生地点三类逐项独立入参，法律特别规定只门控前两款、第三款以条约管辖权为门控，特别规定与条约内容不在本结论内。"
     externalFacts := ["是否在中华人民共和国领域内发生违反治安管理行为", "是否在中华人民共和国船舶和航空器内发生违反治安管理行为", "是否在外国船舶和航空器内发生违反治安管理行为", "法律是否有特别规定", "是否依照国际条约由中华人民共和国行使管辖权"] },
   fun territory chineseCraft foreignCraft specialProvision treatyJurisdiction => ⟨territory.and specialProvision.not, chineseCraft.and specialProvision.not, foreignCraft.and treatyJurisdiction⟩⟩

theorem article5_established :
    (article5.expected .established .negated .negated .negated .negated).firstTrigger = .established ∧ (article5.expected .negated .negated .established .established .established).thirdTrigger = .established := by
  decide

theorem article5_gates :
    (article5.expected .established .negated .negated .undetermined .negated).firstTrigger = .undetermined ∧ (article5.expected .established .negated .negated .established .negated).firstTrigger = .negated ∧ (article5.expected .negated .negated .established .negated .undetermined).thirdTrigger = .undetermined ∧ (article5.expected .negated .established .negated .negated .negated).secondTrigger = .established := by
  decide

theorem article5_characterization (territory : FactStatus) (chineseCraft : FactStatus) (foreignCraft : FactStatus) (specialProvision : FactStatus) (treatyJurisdiction : FactStatus) :
    ((article5.expected territory chineseCraft foreignCraft specialProvision treatyJurisdiction).firstTrigger = .established ↔ territory = .established ∧ specialProvision = .negated) ∧
      ((article5.expected territory chineseCraft foreignCraft specialProvision treatyJurisdiction).secondTrigger = .established ↔ chineseCraft = .established ∧ specialProvision = .negated) ∧
      ((article5.expected territory chineseCraft foreignCraft specialProvision treatyJurisdiction).thirdTrigger = .established ↔ foreignCraft = .established ∧ treatyJurisdiction = .established) := by
  simp [article5, factStatus_and_established_iff, factStatus_not_established_iff]

@[legal_model] def article6 :
    LegalModel (FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 6, "1"⟩, "治安管理处罚必须以事实为依据，与违反治安管理的事实、性质、情节以及社会危害程度相当。实施治安管理处罚，应当公开、公正，尊重和保障人权，保护公民的人格尊严。办理治安案件应当坚持教育与处罚相结合的原则，充分释法说理，教育公民、法人或者其他组织自觉守法。"⟩
     methods := [.literal]
     conclusion := "治安管理处罚必须以事实为依据并与事实性质情节及社会危害程度相当，实施处罚应当公开公正并尊重保障人权；办理治安案件坚持教育与处罚相结合，充分释法说理教育自觉守法。"
     scopeNote := "只核第6条四项原则要求，依次为第一至第四项结论；前两项以实施治安管理处罚为门控、后两项以办理治安案件为门控，相当性与公开公正的具体认定不在本结论内。"
     externalFacts := ["是否实施治安管理处罚", "是否办理治安案件"] },
   fun penalty caseHandling => ⟨penalty, penalty, caseHandling, caseHandling⟩⟩

theorem article6_established :
    (article6.expected .established .established).firstTrigger = .established ∧ (article6.expected .established .established).fourthTrigger = .established := by
  decide

theorem article6_gates :
    (article6.expected .undetermined .established).secondTrigger = .undetermined ∧ (article6.expected .undetermined .established).thirdTrigger = .established ∧ (article6.expected .established .negated).fourthTrigger = .negated := by
  decide

theorem article6_characterization (penalty : FactStatus) (caseHandling : FactStatus) :
    ((article6.expected penalty caseHandling).firstTrigger = .established ↔ penalty = .established) ∧
      ((article6.expected penalty caseHandling).secondTrigger = .established ↔ penalty = .established) ∧
      ((article6.expected penalty caseHandling).thirdTrigger = .established ↔ caseHandling = .established) ∧
      ((article6.expected penalty caseHandling).fourthTrigger = .established ↔ caseHandling = .established) := by
  simp [article6]

@[legal_model] def article7 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 7, "1"⟩, "国务院公安部门负责全国的治安管理工作。县级以上地方各级人民政府公安机关负责本行政区域内的治安管理工作。治安案件的管辖由国务院公安部门规定。"⟩
     methods := [.literal]
     conclusion := "国务院公安部门负责全国治安管理工作并规定治安案件管辖；县级以上地方各级人民政府公安机关负责本行政区域内的治安管理工作。"
     scopeNote := "只核第7条三项职责，依次为全国治安管理工作、本行政区域治安管理工作、治安案件管辖规定；三项逐项独立入参，管辖规定的具体内容不在本结论内。"
     externalFacts := ["是否涉及全国的治安管理工作", "是否涉及本行政区域内的治安管理工作", "是否涉及治安案件的管辖规定"] },
   fun nationalWork localWork jurisdictionRules => ⟨nationalWork, localWork, jurisdictionRules⟩⟩

theorem article7_established :
    (article7.expected .established .established .established).firstTrigger = .established ∧ (article7.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article7_gates :
    (article7.expected .undetermined .established .negated).firstTrigger = .undetermined ∧ (article7.expected .undetermined .established .negated).secondTrigger = .established ∧ (article7.expected .undetermined .established .negated).thirdTrigger = .negated := by
  decide

theorem article7_characterization (nationalWork : FactStatus) (localWork : FactStatus) (jurisdictionRules : FactStatus) :
    ((article7.expected nationalWork localWork jurisdictionRules).firstTrigger = .established ↔ nationalWork = .established) ∧
      ((article7.expected nationalWork localWork jurisdictionRules).secondTrigger = .established ↔ localWork = .established) ∧
      ((article7.expected nationalWork localWork jurisdictionRules).thirdTrigger = .established ↔ jurisdictionRules = .established) := by
  simp [article7]

@[legal_model] def article8 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 8, "1"⟩, "违反治安管理行为对他人造成损害的，除依照本法给予治安管理处罚外，行为人或者其监护人还应当依法承担民事责任。违反治安管理行为构成犯罪，应当依法追究刑事责任的，不得以治安管理处罚代替刑事处罚。"⟩
     methods := [.literal]
     conclusion := "违反治安管理行为对他人造成损害的，行为人或者其监护人还应当依法承担民事责任；构成犯罪应当追究刑事责任的，不得以治安管理处罚代替刑事处罚。"
     scopeNote := "只核第8条民事责任与不得以治安处罚代替刑事处罚两项，依次为第一、第二项结论；损害与构成犯罪逐项独立入参，民事责任范围与犯罪认定不在本结论内。"
     externalFacts := ["违反治安管理行为是否对他人造成损害", "违反治安管理行为是否构成犯罪且应当依法追究刑事责任"] },
   fun damage crime => ⟨damage, crime⟩⟩

theorem article8_established :
    (article8.expected .established .established).firstTrigger = .established ∧ (article8.expected .established .established).secondTrigger = .established := by
  decide

theorem article8_gates :
    (article8.expected .undetermined .established).firstTrigger = .undetermined ∧ (article8.expected .undetermined .established).secondTrigger = .established ∧ (article8.expected .established .negated).secondTrigger = .negated := by
  decide

theorem article8_characterization (damage : FactStatus) (crime : FactStatus) :
    ((article8.expected damage crime).firstTrigger = .established ↔ damage = .established) ∧
      ((article8.expected damage crime).secondTrigger = .established ↔ crime = .established) := by
  simp [article8]

@[legal_model] def article9Mediation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 9, "1"⟩, "对于因民间纠纷引起的打架斗殴或者损毁他人财物等违反治安管理行为，情节较轻的，公安机关可以调解处理。"⟩
     methods := [.literal]
     conclusion := "因民间纠纷引起的打架斗殴、损毁他人财物等违反治安管理行为情节较轻的，公安机关可以调解处理。"
     scopeNote := "只核第9条第一款可以调解处理资格；民间纠纷引起、行为类别、情节较轻须同时确立，打架斗殴、损毁他人财物与等字所指其他行为逐项独立入参，等字范围认定不在本结论内，是否实际调解属裁量。"
     externalFacts := ["是否因民间纠纷引起", "是否打架斗殴", "是否损毁他人财物", "是否属于等字所指其他违反治安管理行为", "是否情节较轻"] },
   fun civilDispute fighting propertyDamage otherAct minorCircumstances => ((civilDispute.and ((fighting.or propertyDamage).or otherAct)).and minorCircumstances)⟩

theorem article9Mediation_established :
    article9Mediation.expected .established .established .negated .negated .established = .established := by
  decide

theorem article9Mediation_gates :
    article9Mediation.expected .established .undetermined .undetermined .undetermined .established = .undetermined ∧ article9Mediation.expected .established .negated .negated .negated .established = .negated ∧ article9Mediation.expected .established .established .undetermined .undetermined .undetermined = .undetermined ∧ article9Mediation.expected .established .negated .established .undetermined .established = .established := by
  decide

theorem article9Mediation_characterization (civilDispute : FactStatus) (fighting : FactStatus) (propertyDamage : FactStatus) (otherAct : FactStatus) (minorCircumstances : FactStatus) :
    (article9Mediation.expected civilDispute fighting propertyDamage otherAct minorCircumstances = .established ↔ civilDispute = .established ∧ (fighting = .established ∨ propertyDamage = .established ∨ otherAct = .established) ∧ minorCircumstances = .established) := by
  simp [article9Mediation, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc, or_assoc]

@[legal_model] def article9Principles :
    LegalModel (FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 9, "2"⟩, "调解处理治安案件，应当查明事实，并遵循合法、公正、自愿、及时的原则，注重教育和疏导，促进化解矛盾纠纷。"⟩
     methods := [.literal]
     conclusion := "调解处理治安案件应当查明事实，遵循合法公正与自愿及时原则，注重教育和疏导促进化解矛盾纠纷。"
     scopeNote := "只核第9条第二款四项调解要求，依次为查明事实、合法公正、自愿及时、教育疏导促进化解；以调解处理治安案件为门控，具体调解过程不在本结论内。"
     externalFacts := ["是否调解处理治安案件"] },
   fun mediation => ⟨mediation, mediation, mediation, mediation⟩⟩

theorem article9Principles_established :
    (article9Principles.expected .established).firstTrigger = .established ∧ (article9Principles.expected .established).fourthTrigger = .established := by
  decide

theorem article9Principles_gates :
    (article9Principles.expected .undetermined).secondTrigger = .undetermined ∧ (article9Principles.expected .negated).thirdTrigger = .negated := by
  decide

theorem article9Principles_characterization (mediation : FactStatus) :
    ((article9Principles.expected mediation).firstTrigger = .established ↔ mediation = .established) ∧
      ((article9Principles.expected mediation).secondTrigger = .established ↔ mediation = .established) ∧
      ((article9Principles.expected mediation).thirdTrigger = .established ↔ mediation = .established) ∧
      ((article9Principles.expected mediation).fourthTrigger = .established ↔ mediation = .established) := by
  simp [article9Principles]

@[legal_model] def article9NoAgreement :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 9, "3"⟩, "经调解未达成协议或者达成协议后不履行的，公安机关应当依照本法的规定对违反治安管理行为作出处理，并告知当事人可以就民事争议依法向人民法院提起民事诉讼。"⟩
     methods := [.literal]
     conclusion := "经调解未达成协议或者达成协议后不履行的，公安机关应当依照本法作出处理，并告知当事人可以就民事争议依法提起民事诉讼。"
     scopeNote := "只核第9条第三款依照本法处理与告知民事诉讼两项，依次为第一、第二项结论；未达成协议与达成后不履行逐项独立入参、任一确立两项均触发，处理内容与民事争议认定不在本结论内。"
     externalFacts := ["经调解是否未达成协议", "是否达成协议后不履行"] },
   fun noAgreement notPerformed => ⟨noAgreement.or notPerformed, noAgreement.or notPerformed⟩⟩

theorem article9NoAgreement_established :
    (article9NoAgreement.expected .established .negated).firstTrigger = .established ∧ (article9NoAgreement.expected .negated .established).secondTrigger = .established := by
  decide

theorem article9NoAgreement_gates :
    (article9NoAgreement.expected .undetermined .undetermined).firstTrigger = .undetermined ∧ (article9NoAgreement.expected .negated .negated).secondTrigger = .negated ∧ (article9NoAgreement.expected .established .undetermined).secondTrigger = .established := by
  decide

theorem article9NoAgreement_characterization (noAgreement : FactStatus) (notPerformed : FactStatus) :
    ((article9NoAgreement.expected noAgreement notPerformed).firstTrigger = .established ↔ noAgreement = .established ∨ notPerformed = .established) ∧
      ((article9NoAgreement.expected noAgreement notPerformed).secondTrigger = .established ↔ noAgreement = .established ∨ notPerformed = .established) := by
  simp [article9NoAgreement, factStatus_or_established_iff]

@[legal_model] def article9PoliceMediationAgreement :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 9, "3"⟩, "经公安机关调解，当事人达成协议的，不予处罚。"⟩
     methods := [.literal]
     conclusion := "经公安机关调解，当事人达成协议的，不予处罚。"
     scopeNote := "只核第9条第三款前句公安机关调解达成协议不予处罚；经公安机关调解与当事人达成协议逐项独立入参、须同时确立，不以自行和解、人民调解、书面申请或者公安机关认可为条件，与第四款分列；达成协议后不履行时依照本法处理与告知另依第三款后句模型，两句衔接待法学复核。"
     externalFacts := ["是否经公安机关调解", "当事人是否达成协议"] },
   fun policeMediation agreementReached => (policeMediation.and agreementReached)⟩

theorem article9PoliceMediationAgreement_established :
    article9PoliceMediationAgreement.expected .established .established = .established ∧
    article9NoAgreement.expected .negated .established = ⟨.established, .established⟩ := by
  decide

theorem article9PoliceMediationAgreement_gates :
    article9PoliceMediationAgreement.expected .undetermined .established = .undetermined ∧
    article9PoliceMediationAgreement.expected .established .negated = .negated ∧
    article9PoliceMediationAgreement.expected .negated .undetermined = .negated := by
  decide

theorem article9PoliceMediationAgreement_characterization (policeMediation : FactStatus) (agreementReached : FactStatus) :
    (article9PoliceMediationAgreement.expected policeMediation agreementReached = .established ↔ policeMediation = .established ∧ agreementReached = .established) := by
  simp [article9PoliceMediationAgreement, factStatus_and_established_iff]

@[legal_model] def article9Settlement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 9, "4"⟩, "对属于第一款规定的调解范围的治安案件，公安机关作出处理决定前，当事人自行和解或者经人民调解委员会调解达成协议并履行，书面申请经公安机关认可的，不予处罚。"⟩
     methods := [.literal]
     conclusion := "属于调解范围的治安案件在处理决定前自行和解，或者经人民调解达成协议并履行，书面申请经公安机关认可的，不予处罚。"
     scopeNote := "只核第9条第四款不予处罚触发；调解范围、处理决定前、自行和解与人民调解达成并履行、书面申请、公安机关认可逐项独立入参，须范围与时点与申请认可同时确立且两条和解路径任一确立；并履行是否同时约束自行和解待法学复核。"
     externalFacts := ["是否属于第一款规定的调解范围", "是否在公安机关作出处理决定前", "当事人是否自行和解", "是否经人民调解委员会调解达成协议并履行", "是否书面申请", "是否经公安机关认可"] },
   fun inScope beforeDecision selfSettlement mediationPerformed writtenApplication approved => ((((inScope.and beforeDecision).and (selfSettlement.or mediationPerformed)).and writtenApplication).and approved)⟩

theorem article9Settlement_established :
    article9Settlement.expected .established .established .established .negated .established .established = .established := by
  decide

theorem article9Settlement_gates :
    article9Settlement.expected .established .established .undetermined .undetermined .established .established = .undetermined ∧ article9Settlement.expected .established .established .negated .negated .established .established = .negated ∧ article9Settlement.expected .established .established .established .undetermined .established .undetermined = .undetermined ∧ article9Settlement.expected .undetermined .established .established .negated .established .established = .undetermined := by
  decide

theorem article9Settlement_characterization (inScope : FactStatus) (beforeDecision : FactStatus) (selfSettlement : FactStatus) (mediationPerformed : FactStatus) (writtenApplication : FactStatus) (approved : FactStatus) :
    (article9Settlement.expected inScope beforeDecision selfSettlement mediationPerformed writtenApplication approved = .established ↔ inScope = .established ∧ beforeDecision = .established ∧ (selfSettlement = .established ∨ mediationPerformed = .established) ∧ writtenApplication = .established ∧ approved = .established) := by
  simp [article9Settlement, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc]

@[legal_model] def article10Kinds :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 10, "1"⟩, "治安管理处罚的种类分为警告、罚款、行政拘留、吊销公安机关发放的许可证件"⟩
     methods := [.literal]
     conclusion := "治安管理处罚种类为警告、罚款、行政拘留、吊销公安机关发放的许可证件四种，拟作处罚属于其中任一种的即为法定种类。"
     scopeNote := "只核第10条第一款四种处罚种类归属；引文止于镜像定义字段所载列举、不编造镜像外文字，四种逐项独立入参，种类外处罚的效力不在本结论内。"
     externalFacts := ["拟作处罚是否为警告", "拟作处罚是否为罚款", "拟作处罚是否为行政拘留", "拟作处罚是否为吊销公安机关发放的许可证件"] },
   fun warning fine detention licenceRevocation => ((warning.or fine).or (detention.or licenceRevocation))⟩

theorem article10Kinds_established :
    article10Kinds.expected .established .negated .negated .negated = .established := by
  decide

theorem article10Kinds_gates :
    article10Kinds.expected .undetermined .undetermined .undetermined .undetermined = .undetermined ∧ article10Kinds.expected .negated .negated .negated .negated = .negated ∧ article10Kinds.expected .negated .negated .established .undetermined = .established := by
  decide

theorem article10Kinds_characterization (warning : FactStatus) (fine : FactStatus) (detention : FactStatus) (licenceRevocation : FactStatus) :
    (article10Kinds.expected warning fine detention licenceRevocation = .established ↔ warning = .established ∨ fine = .established ∨ detention = .established ∨ licenceRevocation = .established) := by
  simp [article10Kinds, factStatus_or_established_iff, or_assoc]

@[legal_model] def article10Foreign :
    LegalModel (FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 10, "2"⟩, "对违反治安管理的外国人，可以附加适用限期出境或者驱逐出境。"⟩
     methods := [.literal]
     conclusion := "对违反治安管理的外国人，可以附加适用限期出境或者驱逐出境，两项附加适用资格并列。"
     scopeNote := "只核第10条第二款限期出境与驱逐出境两项附加适用资格，依次为第一、第二项结论；以违反治安管理的外国人为门控，是否实际附加适用属裁量、外国人认定不在本结论内。"
     externalFacts := ["是否为违反治安管理的外国人"] },
   fun foreignViolator => ⟨foreignViolator, foreignViolator⟩⟩

theorem article10Foreign_established :
    (article10Foreign.expected .established).firstTrigger = .established ∧ (article10Foreign.expected .established).secondTrigger = .established := by
  decide

theorem article10Foreign_gates :
    (article10Foreign.expected .undetermined).firstTrigger = .undetermined ∧ (article10Foreign.expected .negated).secondTrigger = .negated := by
  decide

theorem article10Foreign_characterization (foreignViolator : FactStatus) :
    ((article10Foreign.expected foreignViolator).firstTrigger = .established ↔ foreignViolator = .established) ∧
      ((article10Foreign.expected foreignViolator).secondTrigger = .established ↔ foreignViolator = .established) := by
  simp [article10Foreign]

@[legal_model] def article11Confiscation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 11, "1"⟩, "办理治安案件所查获的毒品、淫秽物品等违禁品，赌具、赌资，吸食、注射毒品的用具以及直接用于实施违反治安管理行为的本人所有的工具，应当收缴，按照规定处理。"⟩
     methods := [.literal]
     conclusion := "办理治安案件查获的毒品、淫秽物品等违禁品，赌具赌资，吸食注射毒品用具，以及直接用于实施违反治安管理行为的本人所有工具，应当收缴并按照规定处理。"
     scopeNote := "只核第11条第一款应当收缴触发；毒品、淫秽物品、等字所指其他违禁品、赌具、赌资、吸食注射毒品用具、本人所有直接用于实施行为的工具逐项独立入参、任一确立即触发，等字范围与收缴后处理规定不在本结论内。"
     externalFacts := ["是否查获毒品", "是否查获淫秽物品", "是否查获等字所指其他违禁品", "是否查获赌具", "是否查获赌资", "是否查获吸食、注射毒品的用具", "是否查获直接用于实施违反治安管理行为的本人所有的工具"] },
   fun drugs obsceneItems otherContraband gamblingTools gamblingFunds drugUseTools ownTools => ((((drugs.or obsceneItems).or otherContraband).or (gamblingTools.or gamblingFunds)).or (drugUseTools.or ownTools))⟩

theorem article11Confiscation_established :
    article11Confiscation.expected .established .negated .negated .negated .negated .negated .negated = .established := by
  decide

theorem article11Confiscation_gates :
    article11Confiscation.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧ article11Confiscation.expected .negated .negated .negated .negated .negated .negated .negated = .negated ∧ article11Confiscation.expected .negated .negated .negated .negated .established .undetermined .undetermined = .established := by
  decide

theorem article11Confiscation_characterization (drugs : FactStatus) (obsceneItems : FactStatus) (otherContraband : FactStatus) (gamblingTools : FactStatus) (gamblingFunds : FactStatus) (drugUseTools : FactStatus) (ownTools : FactStatus) :
    (article11Confiscation.expected drugs obsceneItems otherContraband gamblingTools gamblingFunds drugUseTools ownTools = .established ↔ drugs = .established ∨ obsceneItems = .established ∨ otherContraband = .established ∨ gamblingTools = .established ∨ gamblingFunds = .established ∨ drugUseTools = .established ∨ ownTools = .established) := by
  simp [article11Confiscation, factStatus_or_established_iff, or_assoc]

@[legal_model] def article11Proceeds :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 11, "2"⟩, "违反治安管理所得的财物，追缴退还被侵害人；没有被侵害人的，登记造册，公开拍卖或者按照国家有关规定处理，所得款项上缴国库。"⟩
     methods := [.literal]
     conclusion := "违反治安管理所得财物追缴退还被侵害人；没有被侵害人的登记造册、公开拍卖或者按国家有关规定处理，所得款项上缴国库。"
     scopeNote := "只核第11条第二款追缴退还、登记造册拍卖或按规定处理、所得款项上缴国库三项，依次为第一至第三项结论；所得财物与有无被侵害人分别入参，有无被侵害人未定且所得财物确立时三项均未定，拍卖与处理细则不在本结论内。"
     externalFacts := ["是否为违反治安管理所得的财物", "是否有被侵害人"] },
   fun proceeds hasVictim => ⟨proceeds.and hasVictim, proceeds.and hasVictim.not, proceeds.and hasVictim.not⟩⟩

theorem article11Proceeds_established :
    (article11Proceeds.expected .established .established).firstTrigger = .established ∧ (article11Proceeds.expected .established .negated).secondTrigger = .established ∧ (article11Proceeds.expected .established .negated).thirdTrigger = .established := by
  decide

theorem article11Proceeds_gates :
    (article11Proceeds.expected .established .undetermined).firstTrigger = .undetermined ∧ (article11Proceeds.expected .established .undetermined).secondTrigger = .undetermined ∧ (article11Proceeds.expected .established .established).secondTrigger = .negated ∧ (article11Proceeds.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article11Proceeds_characterization (proceeds : FactStatus) (hasVictim : FactStatus) :
    ((article11Proceeds.expected proceeds hasVictim).firstTrigger = .established ↔ proceeds = .established ∧ hasVictim = .established) ∧
      ((article11Proceeds.expected proceeds hasVictim).secondTrigger = .established ↔ proceeds = .established ∧ hasVictim = .negated) ∧
      ((article11Proceeds.expected proceeds hasVictim).thirdTrigger = .established ↔ proceeds = .established ∧ hasVictim = .negated) := by
  simp [article11Proceeds, factStatus_and_established_iff, factStatus_not_established_iff]

@[legal_model] def article24 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 24, "1"⟩, "对依照本法第十二条规定不予处罚或者依照本法第二十三条规定不执行行政拘留处罚的未成年人，公安机关依照《中华人民共和国预防未成年人犯罪法》的规定采取相应矫治教育等措施"⟩
     methods := [.literal]
     conclusion := "依照第十二条不予处罚或者依照第二十三条不执行行政拘留处罚的未成年人，公安机关依照预防未成年人犯罪法采取相应矫治教育等措施。"
     scopeNote := "只核第24条矫治教育等措施触发；两条路径逐项独立入参且各自编码未成年人与条文来源限定，任一确立即触发，矫治教育措施的具体内容不在本结论内；引文止于镜像规范层所载文字。"
     externalFacts := ["未成年人是否依照第十二条规定不予处罚", "未成年人是否依照第二十三条规定不执行行政拘留处罚"] },
   fun article12Minor article23Minor => article12Minor.or article23Minor⟩

theorem article24_established :
    article24.expected .established .negated = .established := by
  decide

theorem article24_gates :
    article24.expected .undetermined .undetermined = .undetermined ∧ article24.expected .negated .negated = .negated ∧ article24.expected .negated .established = .established ∧ article24.expected .established .undetermined = .established := by
  decide

theorem article24_characterization (article12Minor : FactStatus) (article23Minor : FactStatus) :
    (article24.expected article12Minor article23Minor = .established ↔ article12Minor = .established ∨ article23Minor = .established) := by
  simp [article24, factStatus_or_established_iff]


end CnLaw.Semantics.Administrative.PublicSecurityPenalty.GeneralProvisions
