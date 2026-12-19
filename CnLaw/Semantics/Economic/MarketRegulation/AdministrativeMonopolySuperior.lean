import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反垄断法》第61条：行政垄断的上级机关纠正机制

2022年6月24日修正，2022年8月1日起施行（现行有效，`cn_05_041`）。
官方公开来源：国家法律法规数据库 https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
本模块核验第61条全部款项及紧邻的第39条主体范围，核查统一缺陷账本线索
`10b73ace02eb`：第39条至第45条的禁止主体包含行政机关而未排除国务院；
第61条却把责令改正等处理配置给「上级机关」，对无上级机关者可能形成主体空白。
此处只作防误报核验：候选解释全部 `unverified`，不进入现行规则集，
不作为缺陷入库，待法学复核。

## 共用口径与建模边界
- 原文片段逐字取自国家法律法规数据库公布的《反垄断法》第39条、第61条现行文本（核对日期 2026-12-15；第61条抽取文本分行，分别保留为独立法源）；
- 抽象行政层级以自然数表示，0 表示最高层级（用于检验「上级机关」非空性），
  具体机关身份和中央层级事实由外部核定；
- 「上级机关」是否可扩张解释为其他监督主体仅作为候选解释并列，不擅自定性为
  `legislativeDefect`、`interpretiveGap` 或 `constructiveLeave`；
- 不建模第40条至第45条各具体行政垄断行为类型，也不评价反垄断执法机构调查程序。
-/

namespace CnLaw.Semantics.MarketRegulation.AdministrativeMonopolySuperior

open CnLaw CnLaw.Organization

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and_negated_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and_negated_left (a : FactStatus) : FactStatus.negated.and a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and4_eq_established_iff (a b c d : FactStatus) :
    FactStatus.all [a, b, c, d] = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and5_eq_established_iff (a b c d e : FactStatus) :
    FactStatus.all [a, b, c, d, e] = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established ∧
      e = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第39条：行政垄断禁止主体范围 -/

@[legal_source] def art39Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_041", "2022-08-01", 39, "1"⟩
  quotation := "行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，限定或者变相限定单位或者个人经营、购买、使用其指定的经营者提供的商品。"

@[legal_model] structure MonopolySubjectFacts where
  administrativeOrgan : FactStatus
  authorizedPublicAffairsOrg : FactStatus
  abusesAdministrativePower : FactStatus
  limitsSpecifiedGoods : FactStatus

/-- 第39条主体范围：行政机关或者法律、法规授权的具有管理公共事务职能的组织。 -/
@[legal_model] def monopolySubject (f : MonopolySubjectFacts) : FactStatus :=
  f.administrativeOrgan.or f.authorizedPublicAffairsOrg

/-- 第39条所列行为的违反状态。 -/
@[legal_model] def art39Violation (f : MonopolySubjectFacts) : FactStatus :=
  FactStatus.all
    [monopolySubject f, f.abusesAdministrativePower, f.limitsSpecifiedGoods]

@[legal_model] def subjectModel : LegalModel (MonopolySubjectFacts → FactStatus) :=
  ⟨{ source := art39Source
     methods := [.literal]
     conclusion := "行政垄断禁止主体为行政机关或法律、法规授权的具有管理公共事务职能的组织；条文未明文排除国务院。"
     scopeNote := "仅核对主体类别与第39条列明行为要件，不判断具体机关是否具有该项职权或行为是否成立。"
     externalFacts := ["主体是否属于行政机关或法律、法规授权的具有管理公共事务职能的组织。", "是否滥用行政权力并实施限定交易行为。"] },
   monopolySubject⟩

@[legal_model] def violationModel : LegalModel (MonopolySubjectFacts → FactStatus) :=
  ⟨{ source := art39Source
     methods := [.literal]
     supporting := [⟨art39Source, .relatedProvision, "同款主体与行为要件共同构成违反状态。"⟩]
     conclusion := "第39条违反状态须同时具备法定主体、滥用行政权力及限定或变相限定交易三要件。"
     scopeNote := "不将第39条违反状态直接等同于第61条处理后果。"
     externalFacts := ["主体身份、滥用行政权力与限定交易事实。"] },
   art39Violation⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem monopolySubject_iff (f : MonopolySubjectFacts) :
    monopolySubject f = .established ↔
      f.administrativeOrgan = .established ∨ f.authorizedPublicAffairsOrg = .established := by
  unfold monopolySubject
  exact or_eq_established_iff _ _

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art39Violation_iff (f : MonopolySubjectFacts) :
    art39Violation f = .established ↔
      monopolySubject f = .established ∧ f.abusesAdministrativePower = .established ∧
      f.limitsSpecifiedGoods = .established := by
  unfold art39Violation
  rw [FactStatus.all_eq_established_iff]
  simp [List.mem_cons, forall_eq_or_imp, forall_eq]

/-! ## 第61条：报告、责令改正、处分、建议与特别规定 -/

@[legal_source] def art61ReportSource : LawSource.SourceText where
  provision := ⟨.registered "cn_05_041", "2022-08-01", 61, "1"⟩
  quotation := "行政机关和法律、法规授权的具有管理公共事务职能的组织应当将有关改正情况书面报告上级机关和反垄断执法机构。"

@[legal_source] def art61CorrectionSource : LawSource.SourceText where
  provision := ⟨.registered "cn_05_041", "2022-08-01", 61, "1"⟩
  quotation := "行政机关和法律、法规授权的具有管理公共事务职能的组织滥用行政权力，实施排除、限制竞争行为的，由上级机关责令改正；对直接负责的主管人员和其他直接责任人员依法给予处分。"

@[legal_source] def art61DisciplineSource : LawSource.SourceText where
  provision := ⟨.registered "cn_05_041", "2022-08-01", 61, "1"⟩
  quotation := "对直接负责的主管人员和其他直接责任人员依法给予处分"

@[legal_source] def art61RecommendationSource : LawSource.SourceText where
  provision := ⟨.registered "cn_05_041", "2022-08-01", 61, "1"⟩
  quotation := "反垄断执法机构可以向有关上级机关提出依法处理的建议。"

@[legal_source] def art61SpecialSource : LawSource.SourceText where
  provision := ⟨.registered "cn_05_041", "2022-08-01", 61, "2"⟩
  quotation := "法律、行政法规对行政机关和法律、法规授权的具有管理公共事务职能的组织滥用行政权力实施排除、限制竞争行为的处理另有规定的，依照其规定。"

/-- 第61条共用事实：主体、违法行为、上级机关是否存在、依法处分路径、执法机构参与及特别规定。 -/
@[legal_model] structure SuperiorFacts where
  /-- 已按第61条核定属于行政机关或者法律、法规授权的具有管理公共事务职能的组织（衔接 art61Subject）。 -/
  subject : FactStatus
  /-- 已核定滥用行政权力，实施排除、限制竞争行为（衔接 art61Violation）。 -/
  violation : FactStatus
  /-- 存在法定的行政层级上级机关。 -/
  superiorExists : FactStatus
  /-- 存在依法给予处分的适格主体与规范依据；第61条第1款未将处分权限定于行政上级机关。 -/
  lawfulDisciplineRoute : FactStatus
  /-- 反垄断执法机构可以依法提出处理建议。 -/
  antitrustAgencyInvolved : FactStatus
  /-- 法律、行政法规对该处理另有规定。 -/
  specialProvision : FactStatus

/-- 第61条主体与行为条件分解事实：行政机关或授权组织、滥用行政权力、排除或限制竞争。 -/
@[legal_model] structure Art61ConductFacts where
  administrativeOrgan : FactStatus
  authorizedPublicAffairsOrg : FactStatus
  abusesAdministrativePower : FactStatus
  excludesOrRestrictsCompetition : FactStatus

/-- 第61条主体范围：行政机关或者法律、法规授权的具有管理公共事务职能的组织。 -/
@[legal_model] def art61Subject (f : Art61ConductFacts) : FactStatus :=
  f.administrativeOrgan.or f.authorizedPublicAffairsOrg

/-- 第61条行为条件：具备主体资格并滥用行政权力，实施排除、限制竞争行为。 -/
@[legal_model] def art61Violation (f : Art61ConductFacts) : FactStatus :=
  FactStatus.all
    [art61Subject f, f.abusesAdministrativePower, f.excludesOrRestrictsCompetition]

@[legal_model] def conductModel :
    LegalModel ((Art61ConductFacts → FactStatus) × (Art61ConductFacts → FactStatus)) :=
  ⟨{ source := art61CorrectionSource
     methods := [.literal]
     supporting := [⟨art39Source, .relatedProvision,
       "第39条列举行政机关和授权组织实施行政垄断的具体形式之一。"⟩]
     conclusion := "第61条主体为行政机关或法律、法规授权的具有管理公共事务职能的组织；行为条件为滥用行政权力，实施排除、限制竞争行为，之后才进入上级机关责令改正、处分、建议、书面报告及特别规定衔接。"
     scopeNote := "仅核对主体与行为条件分解，不判断具体行政垄断行为类型或配套规定。"
     externalFacts := ["主体的行政属性或授权属性、是否滥用行政权力及是否实施排除或限制竞争行为。"] },
   (art61Subject, art61Violation)⟩

/-- 第61条主体与行为条件分解的充要条件。防误报；不作为缺陷入库；待法学复核。 -/
theorem art61_conduct_iff (f : Art61ConductFacts) :
    art61Violation f = .established ↔
      (f.administrativeOrgan = .established ∨
        f.authorizedPublicAffairsOrg = .established) ∧
      f.abusesAdministrativePower = .established ∧
      f.excludesOrRestrictsCompetition = .established := by
  unfold art61Violation art61Subject
  rw [FactStatus.all_eq_established_iff]
  simp [List.mem_cons, forall_eq_or_imp, forall_eq, or_eq_established_iff]

/-- 第61条书面报告：无上级机关时报告对象缺位；特别规定另有处理时排除本条。 -/
@[legal_model] def reportAvailable (f : SuperiorFacts) : FactStatus :=
  FactStatus.all [f.subject, f.violation, f.superiorExists, f.specialProvision.not]

/-- 第61条责令改正：义务配置给「上级机关」，特别规定优先。 -/
@[legal_model] def correctionAvailable (f : SuperiorFacts) : FactStatus :=
  FactStatus.all [f.subject, f.violation, f.superiorExists, f.specialProvision.not]

/-- 第61条处分：对直接负责的主管人员和其他直接责任人员依法给予处分；
条文未将处分权限定于行政层级上级机关，故不以上级机关存在为前提。 -/
@[legal_model] def disciplineAvailable (f : SuperiorFacts) : FactStatus :=
  FactStatus.all [f.subject, f.violation, f.lawfulDisciplineRoute, f.specialProvision.not]

/-- 第61条处理建议：反垄断执法机构向有关上级机关提出，要求主体与行为条件成立且上级机关存在。 -/
@[legal_model] def recommendationAvailable (f : SuperiorFacts) : FactStatus :=
  FactStatus.all
    [f.subject, f.violation, f.antitrustAgencyInvolved, f.superiorExists, f.specialProvision.not]

/-- 第61条第2款特别规定是否适用。 -/
@[legal_model] def specialHandlingApplies (f : SuperiorFacts) : FactStatus :=
  f.specialProvision

@[legal_model] def reportModel : LegalModel (SuperiorFacts → FactStatus) :=
  ⟨{ source := art61ReportSource
     methods := [.literal]
     supporting := [⟨art61SpecialSource, .relatedProvision, "第61条第2款特别规定优先，排除本条报告路径。"⟩]
     conclusion := "主体实施滥用行政权力排除、限制竞争行为后，应当将有关改正情况书面报告上级机关和反垄断执法机构；上级机关缺位时报告路径不能成立。"
     scopeNote := "仅判断法定报告路径是否具备列明前提，不判断实际报告是否已经提交或报告期限。"
     externalFacts := ["主体与违法行为是否成立、上级机关是否存在、特别规定是否适用。"] },
   reportAvailable⟩

@[legal_model] def correctionModel : LegalModel (SuperiorFacts → FactStatus) :=
  ⟨{ source := art61CorrectionSource
     methods := [.literal, .systematic]
     supporting := [⟨art39Source, .relatedProvision, "第39条确立行政垄断主体范围。"⟩,
       ⟨art61SpecialSource, .relatedProvision, "第61条第2款允许法律、行政法规另定处理。"⟩]
     conclusion := "第61条对具备主体资格并滥用行政权力、实施排除限制竞争行为者，把责令改正配置给上级机关；对处于行政层级顶端的机关，若无特别规定则可能无适格上级机关。"
     scopeNote := "不判断上位监督机关能否扩张解释，也不将主体空白自动定性为立法瑕疵。"
     externalFacts := ["主体与行为条件成立、上级机关是否存在及特别规定是否适用。"] },
   correctionAvailable⟩

@[legal_model] def disciplineModel : LegalModel (SuperiorFacts → FactStatus) :=
  ⟨{ source := art61DisciplineSource
     methods := [.literal]
     supporting := [⟨art61CorrectionSource, .relatedProvision,
       "处分与责令改正同句出现；条文对作出处分的主体未限定为上级机关。"⟩]
     conclusion := "对直接负责的主管人员和其他直接责任人员依法给予处分；处分路径是否成立取决于主体与违法行为、依法处分的适格主体与依据及特别规定，不以行政层级上级机关存在为前提。"
     scopeNote := "不判断处分种类、程序或责任人员身份；具体处分主体与依据由外部核定，不将处分权限定于上级机关。"
     externalFacts := ["主体与行为条件是否成立、是否存在依法给予处分的适格主体与依据、特别规定是否适用。"] },
   disciplineAvailable⟩

@[legal_model] def recommendationModel : LegalModel (SuperiorFacts → FactStatus) :=
  ⟨{ source := art61RecommendationSource
     methods := [.literal]
     supporting := [⟨art61CorrectionSource, .relatedProvision, "建议对象为「有关上级机关」。"⟩]
     conclusion := "对主体和行为条件成立者，反垄断执法机构可以向有关上级机关提出依法处理的建议；建议对象仍以上级机关存在为前提。"
     scopeNote := "不判断建议是否必须被采纳，也不判断执法机构内部程序。"
     externalFacts := ["执法机构是否可提出建议、主体与行为条件及上级机关是否存在。"] },
   recommendationAvailable⟩

@[legal_model] def specialModel : LegalModel (SuperiorFacts → FactStatus) :=
  ⟨{ source := art61SpecialSource
     methods := [.literal]
     conclusion := "法律、行政法规对行政机关和授权组织滥用行政权力实施排除、限制竞争行为的处理另有规定时，依照其规定，不适用第61条默认处理路径。"
     scopeNote := "不判断是否存在其他法律、行政法规的特别规定，该事实由外部核定。"
     externalFacts := ["是否存在法律、行政法规另有处理规定。"] },
   specialHandlingApplies⟩

/-- 第61条默认路径在无上级机关且无特别规定时的空白状态。 -/
@[legal_model] def defaultMechanismGap (f : SuperiorFacts) : FactStatus :=
  FactStatus.all [f.subject, f.violation, f.superiorExists.not, f.specialProvision.not]

@[legal_model] def gapModel : LegalModel (SuperiorFacts → FactStatus) :=
  ⟨{ source := art61CorrectionSource
     methods := [.literal, .systematic]
     supporting := [⟨art61SpecialSource, .relatedProvision, "特别规定可另行提供处理路径，故排除空白判断。"⟩]
     conclusion := "主体与滥用行政权力实施排除限制竞争行为成立、无上级机关且无特别规定时，第61条默认纠正机制缺乏适格主体。"
     scopeNote := "仅刻画第61条文本内部的默认机制缺口，不区分立法瑕疵、解释空白或有意留白。"
     externalFacts := ["主体、违法行为、上级机关是否存在及特别规定是否适用。"] },
   defaultMechanismGap⟩

/-- 抽象行政层级的上级机关存在性：0 为最高层级，不存在行政层级上级。 -/
@[legal_model] def hierarchicalSuperiorStatus (level : Nat) : FactStatus :=
  if level = 0 then .negated else .established

@[legal_model] def hierarchyModel : LegalModel (Nat → FactStatus) :=
  ⟨{ source := art61CorrectionSource
     methods := [.literal]
     conclusion := "在抽象行政层级中，最高层级（0）不存在上一级行政机关，其余层级存在上级机关；国务院属于最高层级由外部宪法与组织法事实核定。"
     scopeNote := "仅检验「上级机关」主体非空性，不代替具体机关层级与身份核定。"
     assumptions := ["自然数 0 表示行政层级顶端，正数表示存在上一级层级。"]
     externalFacts := ["具体机关所处的行政层级及其是否为国务院。"] },
   hierarchicalSuperiorStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem reportAvailable_iff (f : SuperiorFacts) :
    reportAvailable f = .established ↔
      f.subject = .established ∧ f.violation = .established ∧
      f.superiorExists = .established ∧ f.specialProvision = .negated := by
  unfold reportAvailable
  rw [and4_eq_established_iff]
  simp [not_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem correctionAvailable_iff (f : SuperiorFacts) :
    correctionAvailable f = .established ↔
      f.subject = .established ∧ f.violation = .established ∧
      f.superiorExists = .established ∧ f.specialProvision = .negated := by
  unfold correctionAvailable
  rw [and4_eq_established_iff]
  simp [not_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem recommendationAvailable_iff (f : SuperiorFacts) :
    recommendationAvailable f = .established ↔
      f.subject = .established ∧ f.violation = .established ∧
      f.antitrustAgencyInvolved = .established ∧ f.superiorExists = .established ∧
      f.specialProvision = .negated := by
  unfold recommendationAvailable
  rw [and5_eq_established_iff]
  simp [not_eq_established_iff]

/-- 处分路径的充要条件：主体与违法行为成立、存在依法处分的适格主体与依据且无特别规定；
不以行政层级上级机关存在为前提。防误报；不作为缺陷入库；待法学复核。 -/
theorem disciplineAvailable_iff (f : SuperiorFacts) :
    disciplineAvailable f = .established ↔
      f.subject = .established ∧ f.violation = .established ∧
      f.lawfulDisciplineRoute = .established ∧ f.specialProvision = .negated := by
  unfold disciplineAvailable
  rw [and4_eq_established_iff]
  simp [not_eq_established_iff]

/-- 合成对照：无行政层级上级机关时，责令改正路径不能成立，
但存在依法处分的适格主体与依据时，处分路径仍可成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem discipline_without_superior :
    let f : SuperiorFacts :=
      { subject := .established, violation := .established,
        superiorExists := .negated, lawfulDisciplineRoute := .established,
        antitrustAgencyInvolved := .negated, specialProvision := .negated }
    correctionAvailable f = .negated ∧ disciplineAvailable f = .established := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem defaultMechanismGap_iff (f : SuperiorFacts) :
    defaultMechanismGap f = .established ↔
      f.subject = .established ∧ f.violation = .established ∧
      f.superiorExists = .negated ∧ f.specialProvision = .negated := by
  unfold defaultMechanismGap
  rw [and4_eq_established_iff]
  simp [not_eq_established_iff]

/-- 特别规定与默认路径互斥：特别规定成立时，默认纠正路径不成立（改依特别规定处理）。
防误报；不作为缺陷入库；待法学复核。 -/
theorem special_displaces_default (f : SuperiorFacts)
    (hs : f.specialProvision = .established) :
    correctionAvailable f = .negated ∧ defaultMechanismGap f = .negated := by
  unfold correctionAvailable defaultMechanismGap
  simp [FactStatus.all, FactStatus.not, hs, and_negated_right, and_negated_left]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem hierarchy_iff (level : Nat) :
    hierarchicalSuperiorStatus level = .negated ↔ level = 0 := by
  unfold hierarchicalSuperiorStatus
  by_cases h : level = 0 <;> simp [h]

/-- 合成对照：国务院所处最高层级（level 0）无上级机关且无特别规定时，
书面报告、责令改正与处理建议三条默认路径均不能成立；特别规定成立则排除空白判断。
防误报；不作为缺陷入库；待法学复核。 -/
theorem top_level_gap_examples :
    let f : SuperiorFacts :=
      { subject := .established, violation := .established,
        superiorExists := hierarchicalSuperiorStatus 0,
        lawfulDisciplineRoute := .established,
        antitrustAgencyInvolved := .established, specialProvision := .negated }
    hierarchicalSuperiorStatus 0 = .negated ∧
    reportAvailable f = .negated ∧
    correctionAvailable f = .negated ∧
    recommendationAvailable f = .negated ∧
    defaultMechanismGap f = .established ∧
    defaultMechanismGap { f with specialProvision := .established } = .negated ∧
    defaultMechanismGap { f with superiorExists := hierarchicalSuperiorStatus 1 } =
      .negated := by
  decide

/-! ## 候选解释：上级机关是否可扩张解释为其他监督主体 -/

@[legal_model] structure SupervisorCase where
  subject : FactStatus
  violation : FactStatus
  hierarchicalSuperior : FactStatus
  otherSupervisor : FactStatus
  specialProvision : FactStatus

/-- 严格文义：只有行政层级上级机关才属于「上级机关」。 -/
@[legal_model] def literalGap (c : SupervisorCase) : FactStatus :=
  FactStatus.all
    [c.subject, c.violation, c.hierarchicalSuperior.not, c.specialProvision.not]

/-- 扩张候选：其他有权监督主体也可视为「有关上级机关」提供纠正路径。 -/
@[legal_model] def extendedGap (c : SupervisorCase) : FactStatus :=
  FactStatus.all
    [c.subject, c.violation,
     (c.hierarchicalSuperior.or c.otherSupervisor).not, c.specialProvision.not]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem literalGap_iff (c : SupervisorCase) :
    literalGap c = .established ↔
      c.subject = .established ∧ c.violation = .established ∧
      c.hierarchicalSuperior = .negated ∧ c.specialProvision = .negated := by
  unfold literalGap
  rw [and4_eq_established_iff]
  simp [not_eq_established_iff]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem extendedGap_iff (c : SupervisorCase) :
    extendedGap c = .established ↔
      c.subject = .established ∧ c.violation = .established ∧
      c.hierarchicalSuperior = .negated ∧ c.otherSupervisor = .negated ∧
      c.specialProvision = .negated := by
  unfold extendedGap
  rw [and4_eq_established_iff]
  simp [not_eq_established_iff, FactStatus.or_eq_negated_iff, and_assoc]

@[legal_model] def superiorCandidateModel :
    LegalModel ((SupervisorCase → FactStatus) × (SupervisorCase → FactStatus)) :=
  ⟨{ source := art61CorrectionSource
     methods := [.literal, .systematic]
     supporting := [⟨art61SpecialSource, .relatedProvision,
       "第61条第2款为特别处理留出接口；其他监督主体解释仅为候选。"⟩]
     conclusion := "第61条「上级机关」通常指行政层级上级；是否可扩张包含其他监督主体形成两种候选解释，均待复核。"
     scopeNote := "候选解释全部 unverified，不进入现行规则集；不判定何种解释为有权解释。"
     externalFacts := ["行政层级上级是否存在、是否另有监督主体被指定及特别规定是否适用。"] },
   (literalGap, extendedGap)⟩

@[legal_auxiliary "第61条上级机关扩张解释的候选记录，非现行法律判断"]
def literalSuperiorCandidate : Interpretation.Candidate SupervisorCase where
  id := "antitrust-art61-literal-superior"
  provisionId := "cn_05_041#art61"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第61条「上级机关」限行政层级上级的文义假设"
             effectiveDate := some 20220801
             scopeNote := "仅检验上级机关是否限于行政层级上级，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => literalGap c = .established

@[legal_auxiliary "第61条上级机关扩张解释的候选记录，非现行法律判断"]
def extendedSupervisorCandidate : Interpretation.Candidate SupervisorCase where
  id := "antitrust-art61-extended-supervisor"
  provisionId := "cn_05_041#art61"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第61条「上级机关」可含其他有权监督主体的候选假设"
             effectiveDate := some 20220801
             scopeNote := "仅检验其他监督主体能否填补上级机关缺位，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => extendedGap c = .established

/-- 逐案充要条件：对任一具体案件，两候选解释在该案上发生分歧，当且仅当
主体与违法行为成立、无特别规定、行政层级上级缺位而其他监督主体未被否定。
两候选均不进入现行规则集，且对全部案件适用（`applies` 恒真），故分歧只取决于
`literalGap`/`extendedGap` 的逐案取值。
防误报；不作为缺陷入库；待法学复核。 -/
theorem superior_candidates_disagree_iff (c : SupervisorCase) :
    literalSuperiorCandidate.isCurrent = false ∧
    extendedSupervisorCandidate.isCurrent = false ∧
    literalSuperiorCandidate.applies c ∧ extendedSupervisorCandidate.applies c ∧
    (Interpretation.DisagreeOn (fun d => d = c)
      literalSuperiorCandidate.holds extendedSupervisorCandidate.holds ↔
      c.subject = .established ∧ c.violation = .established ∧
      c.specialProvision = .negated ∧ c.hierarchicalSuperior = .negated ∧
      c.otherSupervisor ≠ .negated) := by
  refine ⟨rfl, rfl, trivial, trivial, ?_⟩
  constructor
  · rintro ⟨d, hd, hdiff⟩
    rw [hd] at hdiff
    rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : literalGap c = .established := by
        simpa [literalSuperiorCandidate] using h1
      have h2' : ¬ extendedGap c = .established := by
        simpa [extendedSupervisorCandidate] using h2
      have hl := (literalGap_iff c).mp h1'
      refine ⟨hl.1, hl.2.1, hl.2.2.2, hl.2.2.1, ?_⟩
      intro ho
      apply h2'
      rw [extendedGap_iff]
      exact ⟨hl.1, hl.2.1, hl.2.2.1, ho, hl.2.2.2⟩
    · have h1' : extendedGap c = .established := by
        simpa [extendedSupervisorCandidate] using h1
      have h2' : ¬ literalGap c = .established := by
        simpa [literalSuperiorCandidate] using h2
      have he := (extendedGap_iff c).mp h1'
      have hlit : literalGap c = .established := by
        rw [literalGap_iff]
        exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.2⟩
      exact absurd hlit h2'
  · rintro ⟨hs, hv, hsp, hh, hon⟩
    refine ⟨c, rfl, Or.inl ⟨?_, ?_⟩⟩
    · have hlit : literalGap c = .established := by
        rw [literalGap_iff]
        exact ⟨hs, hv, hh, hsp⟩
      simpa [literalSuperiorCandidate] using hlit
    · intro hext
      have hx : extendedGap c = .established := by
        simpa [extendedSupervisorCandidate] using hext
      have := (extendedGap_iff c).mp hx
      exact hon this.2.2.2.1

/-- 合成对照：仅改变是否存在其他监督主体或特别规定，观察候选结论与缺口。
防误报；不作为缺陷入库；待法学复核。 -/
theorem superiorCandidateExamples :
    let c : SupervisorCase :=
      { subject := .established, violation := .established,
        hierarchicalSuperior := .negated, otherSupervisor := .established,
        specialProvision := .negated }
    literalGap c = .established ∧
    extendedGap c = .negated ∧
    extendedGap { c with hierarchicalSuperior := .established } = .negated ∧
    extendedGap { c with specialProvision := .established } = .negated := by
  decide

end CnLaw.Semantics.MarketRegulation.AdministrativeMonopolySuperior
