import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 禁用设备与材料、危害作业转移及隐瞒危害采用的责任
《中华人民共和国职业病防治法》第30至32条。2018-12-29 第四次修正并施行，2026-12-30 核对。
https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992844.html
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201912/t20191211_1055760.html

按同一主体、同一标的或作业及同一时点核查。对第31条双方，固定同一作业与同一接收者。
明令禁用的依据、防护条件、职业病危害、隐瞒、后果及其归属均从外部查证。否定只排除所查条款的结论。
-/

namespace CnLaw.Semantics.Social.OccupationalDisease.ProhibitedInputsAndTransfers
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive HazardRule where
  | prohibited
  | outbound
  | inbound
  | awareness
  | consequence
  deriving Repr, DecidableEq

@[legal_model] def prohibitedClause : LegalModel (List HazardRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_015", "2018-12-29"⟩ (ArticleId.ordinary 30) "1"
       "任何单位和个人不得生产、经营、进口和使用国家明令禁止使用的可能产生职业病危害的设备或者材料。"
     methods := [.literal]
     conclusion := "任何单位和个人都不得生产、经营、进口或使用同时符合明令禁用及可能产生职业病危害条件的设备或材料。"
     scopeNote := "逐人逐物核对任一行为，处罚路径另查第75、76条。" },
    [.prohibited]⟩

@[legal_model] def prohibitedMapping : LegalModel.EnumerationMapping prohibitedClause :=
  prohibitedClause.mapSingleExplicit
    "任何单位和个人不得生产、经营、进口和使用国家明令禁止使用的可能产生职业病危害的设备或者材料" [.prohibited]

@[norm_projection] def prohibitedProjection :
    LegalModel.EnumerationProjection prohibitedClause :=
  prohibitedMapping.statement .prohibition "任何单位和个人"
    (decode := prohibitedMapping.decodeExact
      "生产、经营、进口和使用国家明令禁止使用的可能产生职业病危害的设备或者材料"
      "任何单位和个人不得生产、经营、进口和使用国家明令禁止使用的可能产生职业病危害的设备或者材料")
    (wrongActors := ["仅限用人单位"])

@[legal_model] def outboundClause : LegalModel (List HazardRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_015", "2018-12-29"⟩ (ArticleId.ordinary 31) "1"
       "任何单位和个人不得将产生职业病危害的作业转移给不具备职业病防护条件的单位和个人。"
     methods := [.literal]
     conclusion := "不得向不具备职业病防护条件的接收者转移产生职业病危害的作业。"
     scopeNote := "转出行为单独查明，不以对方防护条件尚未查清代替查明欠缺。" },
    [.outbound]⟩

@[legal_model] def outboundMapping : LegalModel.EnumerationMapping outboundClause :=
  outboundClause.mapSingleExplicit
    "任何单位和个人不得将产生职业病危害的作业转移给不具备职业病防护条件的单位和个人" [.outbound]

@[norm_projection] def outboundProjection :
    LegalModel.EnumerationProjection outboundClause :=
  outboundMapping.statement .prohibition "任何单位和个人"
    (decode := outboundMapping.decodeExact
      "将产生职业病危害的作业转移给不具备职业病防护条件的单位和个人"
      "任何单位和个人不得将产生职业病危害的作业转移给不具备职业病防护条件的单位和个人")
    (wrongActors := ["只限实际雇主"])

@[legal_model] def inboundClause : LegalModel (List HazardRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_015", "2018-12-29"⟩ (ArticleId.ordinary 31) "1"
       "不具备职业病防护条件的单位和个人不得接受产生职业病危害的作业。"
     methods := [.literal]
     conclusion := "缺少职业病防护条件的单位或个人不得接受产生职业病危害的作业。"
     scopeNote := "核对接受者及其防护条件，不以转出一方的条件代替。" },
    [.inbound]⟩

@[legal_model] def inboundMapping : LegalModel.EnumerationMapping inboundClause :=
  inboundClause.mapSingleExplicit
    "不具备职业病防护条件的单位和个人不得接受产生职业病危害的作业" [.inbound]

@[norm_projection] def inboundProjection :
    LegalModel.EnumerationProjection inboundClause :=
  inboundMapping.statement .prohibition "不具备职业病防护条件的单位和个人"
    (decode := inboundMapping.decodeExact
      "接受产生职业病危害的作业"
      "不具备职业病防护条件的单位和个人不得接受产生职业病危害的作业")
    (wrongActors := ["转出作业的一方"])

@[legal_model] def awarenessClause : LegalModel (List HazardRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_015", "2018-12-29"⟩ (ArticleId.ordinary 32) "1"
       "用人单位对采用的技术、工艺、设备、材料，应当知悉其产生的职业病危害"
     methods := [.literal]
     conclusion := "用人单位须知悉采用的技术、工艺、设备、材料所产生的职业病危害。"
     scopeNote := "对具体采用对象核查知悉要求，不从未查明知悉推定隐瞒。" },
    [.awareness]⟩

@[legal_model] def awarenessMapping : LegalModel.EnumerationMapping awarenessClause :=
  awarenessClause.mapSingleExplicit
    "用人单位对采用的技术、工艺、设备、材料，应当知悉其产生的职业病危害" [.awareness]

@[norm_projection] def awarenessProjection :
    LegalModel.EnumerationProjection awarenessClause :=
  awarenessMapping.statement .duty "用人单位"
    (decode := awarenessMapping.decodeExact
      "知悉其产生的职业病危害"
      "用人单位对采用的技术、工艺、设备、材料，应当知悉其产生的职业病危害")
    (prerequisites := ["对采用的技术、工艺、设备、材料"])
    (wrongActors := ["一般供货商"])

@[legal_model] def consequenceClause : LegalModel (List HazardRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_015", "2018-12-29"⟩ (ArticleId.ordinary 32) "1"
       "对有职业病危害的技术、工艺、设备、材料隐瞒其危害而采用的，对所造成的职业病危害后果承担责任。"
     methods := [.literal]
     conclusion := "用人单位隐瞒所涉危害而采用的，对由此造成的职业病危害后果承担责任。"
     scopeNote := "后果与因果关系分别认定，不在此判定具体罚则、赔偿路径或数额。" },
    [.consequence]⟩

@[legal_model] def consequenceMapping : LegalModel.EnumerationMapping consequenceClause :=
  consequenceClause.mapSingleExplicit
    "对有职业病危害的技术、工艺、设备、材料隐瞒其危害而采用的，对所造成的职业病危害后果承担责任" [.consequence]

@[norm_projection] def consequenceProjection :
    LegalModel.EnumerationProjection consequenceClause :=
  consequenceMapping.statement .penalty "用人单位"
    (decode := consequenceMapping.decodeExact
      "对所造成的职业病危害后果承担责任"
      "对有职业病危害的技术、工艺、设备、材料隐瞒其危害而采用的，对所造成的职业病危害后果承担责任")
    (prerequisites := ["对有职业病危害的技术、工艺、设备、材料隐瞒其危害而采用"])
    (wrongActors := ["一般供货商"])

example :
    [prohibitedClause.expected, outboundClause.expected, inboundClause.expected,
     awarenessClause.expected, consequenceClause.expected].flatten =
     [.prohibited, .outbound, .inbound, .awareness, .consequence] := rfl

/-! ## 第30条 明令禁用、危害可能性和四类行为 -/

@[legal_model] structure Dealing where
  equipment : FactStatus
  material : FactStatus
  nationalUseBan : FactStatus
  mayCauseHazard : FactStatus
  produced : FactStatus
  traded : FactStatus
  imported : FactStatus
  used : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def dealingBreach : LegalModel (Dealing → FactStatus) :=
  ⟨{ source := prohibitedClause.reading.source
     methods := [.literal]
     conclusion := "所查单位或个人就明令禁用且可能产生职业病危害的设备或材料实施了至少一种被禁止的行为。"
     scopeNote := "明令禁止使用须落实到该标的和行为发生时。无须先发生实际损害，也无须兼有四种行为。"
     externalFacts := ["是否设备或材料，是否为国家明令禁止使用的标的，是否可能产生职业病危害。",
       "同一单位或个人对该标的是否有生产、经营、进口、使用行为，分别核实。"] },
    fun c => ((c.equipment.or c.material).and (c.nationalUseBan.and c.mayCauseHazard)).and
      ((c.produced.or c.traded).or (c.imported.or c.used))⟩

theorem dealing_breach_iff (c : Dealing) :
    dealingBreach.expected c = .established ↔
      ((c.equipment = .established ∨ c.material = .established) ∧
        (c.nationalUseBan = .established ∧ c.mayCauseHazard = .established)) ∧
      ((c.produced = .established ∨ c.traded = .established) ∨
        (c.imported = .established ∨ c.used = .established)) := by
  simp only [dealingBreach, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem dealing_breach_excluded (c : Dealing) :
    dealingBreach.expected c = .negated ↔
      ((c.equipment = .negated ∧ c.material = .negated) ∨
        (c.nationalUseBan = .negated ∨ c.mayCauseHazard = .negated)) ∨
      ((c.produced = .negated ∧ c.traded = .negated) ∧
        (c.imported = .negated ∧ c.used = .negated)) := by
  simp only [dealingBreach, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem import_without_use :
    let c : Dealing := ⟨.negated, .established, .established, .established,
      .negated, .negated, .established, .negated⟩
    dealingBreach.expected c = .established ∧
    dealingBreach.expected { c with nationalUseBan := .undetermined } = .undetermined ∧
    dealingBreach.expected { c with nationalUseBan := .negated } = .negated ∧
    dealingBreach.expected { c with mayCauseHazard := .negated } = .negated ∧
    dealingBreach.expected { c with imported := .negated } = .negated := by decide

theorem dealing_source :
    prohibitedClause.reading.source.provision =
      ⟨.registered "cn_06_015", "2018-12-29", ArticleId.ordinary 30, "1"⟩ := rfl

/-! ## 第31条 同一作业的转出与接受 -/

@[legal_model] structure Assignment where
  hazardousWork : FactStatus
  recipientProtected : FactStatus
  transferred : FactStatus
  accepted : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def transferBreach : LegalModel (Assignment → FactStatus) :=
  ⟨{ source := outboundClause.reading.source
     methods := [.literal]
     conclusion := "转出一方已向不具备职业病防护条件的接收者转移产生职业病危害的作业。"
     scopeNote := "不另设转出者须为用人单位或自身也缺少防护条件的限制。"
     externalFacts := ["作业是否产生职业病危害，接收者是否具备职业病防护条件，转出行为是否成立。"] },
    fun c => (c.hazardousWork.and c.recipientProtected.not).and c.transferred⟩

@[legal_model] def acceptanceBreach : LegalModel (Assignment → FactStatus) :=
  ⟨{ source := inboundClause.reading.source
     methods := [.literal]
     conclusion := "不具备职业病防护条件的单位或个人已接受产生职业病危害的作业。"
     scopeNote := "单独核实接收者的接受行为，不能仅由转出方记录直接推定。"
     externalFacts := ["作业是否产生职业病危害，接收者是否具备职业病防护条件，接受行为是否成立。"] },
    fun c => (c.hazardousWork.and c.recipientProtected.not).and c.accepted⟩

theorem transfer_breach_iff (c : Assignment) :
    transferBreach.expected c = .established ↔
      (c.hazardousWork = .established ∧ c.recipientProtected = .negated) ∧
      c.transferred = .established := by
  simp only [transferBreach, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem transfer_breach_excluded (c : Assignment) :
    transferBreach.expected c = .negated ↔
      (c.hazardousWork = .negated ∨ c.recipientProtected = .established) ∨
      c.transferred = .negated := by
  simp only [transferBreach, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem acceptance_breach_iff (c : Assignment) :
    acceptanceBreach.expected c = .established ↔
      (c.hazardousWork = .established ∧ c.recipientProtected = .negated) ∧
      c.accepted = .established := by
  simp only [acceptanceBreach, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem acceptance_breach_excluded (c : Assignment) :
    acceptanceBreach.expected c = .negated ↔
      (c.hazardousWork = .negated ∨ c.recipientProtected = .established) ∨
      c.accepted = .negated := by
  simp only [acceptanceBreach, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem separate_acts (c : Assignment) (other : FactStatus) :
    transferBreach.expected { c with accepted := other } = transferBreach.expected c ∧
    acceptanceBreach.expected { c with transferred := other } = acceptanceBreach.expected c :=
  ⟨rfl, rfl⟩

theorem shared_protection_boundary (c : Assignment) (h : c.recipientProtected = .established) :
    transferBreach.expected c = .negated ∧ acceptanceBreach.expected c = .negated :=
  ⟨(transfer_breach_excluded c).2 (.inl (.inr h)),
    (acceptance_breach_excluded c).2 (.inl (.inr h))⟩

theorem transfer_and_open_acceptance :
    let c : Assignment := ⟨.established, .negated, .established, .undetermined⟩
    transferBreach.expected c = .established ∧
    acceptanceBreach.expected c = .undetermined ∧
    acceptanceBreach.expected { c with accepted := .established } = .established ∧
    transferBreach.expected { c with recipientProtected := .undetermined } =
      .undetermined := by decide

theorem assignment_sources :
    [outboundClause.reading, inboundClause.reading].map (·.source.provision) =
      List.replicate 2 ⟨.registered "cn_06_015", "2018-12-29", ArticleId.ordinary 31, "1"⟩ := rfl

/-! ## 第32条 采用对象、特定危害与所致后果 -/

@[legal_model] structure Adoption where
  employerDutyApplies : FactStatus
  technology : FactStatus
  process : FactStatus
  equipment : FactStatus
  material : FactStatus
  adopted : FactStatus
  hazard : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def specificHazard : LegalModel (Adoption → FactStatus) :=
  ⟨{ source := awarenessClause.reading.source
     methods := [.literal]
     conclusion := "所查用人单位应知悉其采用的该项技术、工艺、设备或材料产生的这项职业病危害。"
     scopeNote := "只问对特定危害的知悉义务，不据此免除查明危害的工作。用工主体适用范围另核。"
     externalFacts := ["是否适用用人单位义务，采用对象属于技术、工艺、设备或材料中的哪一类。",
       "是否已采用该对象，所查职业病危害是否确由该对象产生。"] },
    fun c => (c.employerDutyApplies.and
      ((c.technology.or c.process).or (c.equipment.or c.material))).and (c.adopted.and c.hazard)⟩

theorem specific_hazard_iff (c : Adoption) :
    specificHazard.expected c = .established ↔
      (c.employerDutyApplies = .established ∧
        ((c.technology = .established ∨ c.process = .established) ∨
          (c.equipment = .established ∨ c.material = .established))) ∧
      (c.adopted = .established ∧ c.hazard = .established) := by
  simp only [specificHazard, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem specific_hazard_excluded (c : Adoption) :
    specificHazard.expected c = .negated ↔
      (c.employerDutyApplies = .negated ∨
        ((c.technology = .negated ∧ c.process = .negated) ∧
          (c.equipment = .negated ∧ c.material = .negated))) ∨
      (c.adopted = .negated ∨ c.hazard = .negated) := by
  simp only [specificHazard, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] def knowledgeGap : LegalModel (Adoption → FactStatus → FactStatus) :=
  ⟨{ source := awarenessClause.reading.source
     methods := [.literal]
     conclusion := "应知悉所查具体职业病危害但未实际知悉。"
     scopeNote := "知悉证据不全不能直接作未实际知悉处理。知悉本身不能替代对劳动者的告知。"
     externalFacts := ["采用及特定危害的事实，是否实际知悉该危害。"] },
    fun c aware => (specificHazard.expected c).and aware.not⟩

theorem knowledge_gap_iff (c : Adoption) (a : FactStatus) :
    knowledgeGap.expected c a = .established ↔
      specificHazard.expected c = .established ∧ a = .negated := by
  simp only [knowledgeGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem knowledge_gap_excluded (c : Adoption) (a : FactStatus) :
    knowledgeGap.expected c a = .negated ↔
      specificHazard.expected c = .negated ∨ a = .established := by
  simp only [knowledgeGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

@[legal_model] structure Consequences where
  concealedOnAdoption : FactStatus
  consequenceOccurred : FactStatus
  causedByAdoption : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def consequenceLiability : LegalModel (Adoption → Consequences → FactStatus) :=
  ⟨{ source := consequenceClause.reading.source
     methods := [.literal]
     conclusion := "隐瞒该危害而采用的用人单位，对由此造成的所查职业病危害后果承担责任。"
     scopeNote := "复用主体、对象、采用和危害范围，不要求先证明用人单位未实际知悉，不从先后顺序推断因果。"
     externalFacts := ["采用及特定危害的事实，是否隐瞒该危害而采用，是否发生所查后果。",
       "该后果与本次隐瞒危害而采用的行为之间是否有因果关系。"] },
    fun c r => (specificHazard.expected c).and
      (r.concealedOnAdoption.and (r.consequenceOccurred.and r.causedByAdoption))⟩

theorem consequence_liability_iff (c : Adoption) (r : Consequences) :
    consequenceLiability.expected c r = .established ↔
      specificHazard.expected c = .established ∧
      (r.concealedOnAdoption = .established ∧
        (r.consequenceOccurred = .established ∧ r.causedByAdoption = .established)) := by
  simp only [consequenceLiability, FactStatus.and_eq_established_iff]

theorem consequence_liability_excluded (c : Adoption) (r : Consequences) :
    consequenceLiability.expected c r = .negated ↔
      specificHazard.expected c = .negated ∨
      (r.concealedOnAdoption = .negated ∨
        (r.consequenceOccurred = .negated ∨ r.causedByAdoption = .negated)) := by
  simp only [consequenceLiability, FactStatus.and_eq_negated_iff]

theorem knowledge_and_concealment :
    let c : Adoption := ⟨.established, .negated, .established, .negated,
      .negated, .established, .established⟩
    let r : Consequences := ⟨.established, .established, .established⟩
    knowledgeGap.expected c .established = .negated ∧
    consequenceLiability.expected c r = .established ∧
    consequenceLiability.expected c { r with causedByAdoption := .undetermined } = .undetermined ∧
    knowledgeGap.expected c .negated = .established ∧
    consequenceLiability.expected c { r with concealedOnAdoption := .negated } = .negated := by
  decide

theorem adoption_sources :
    [awarenessClause.reading, consequenceClause.reading].map (·.source.provision) =
      List.replicate 2 ⟨.registered "cn_06_015", "2018-12-29", ArticleId.ordinary 32, "1"⟩ := rfl

end CnLaw.Semantics.Social.OccupationalDisease.ProhibitedInputsAndTransfers
