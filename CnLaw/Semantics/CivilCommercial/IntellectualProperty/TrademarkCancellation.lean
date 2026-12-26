import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions

/-!
# 注册商标撤销申请、专用权终止与宣告无效
《中华人民共和国商标法》2019 年第四次修正（2019-11-01 施行）第47、49、55条。
https://www.cnipa.gov.cn/art/2019/7/30/art_95_28179.html
《中华人民共和国商标法实施条例》2014 年修订（2014-05-01 施行）第66条第3款。
https://www.cnipa.gov.cn/art/2014/4/29/art_525_145963.html

逐一核对国内注册商标的一项核定商品，仅适用上述版本。2027-01-01 起施行的新法另核。
申请事由、决定生效和权利终止分别查询。宣告无效的溯及力另有独立限制。
-/
namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.TrademarkCancellation
open CnLaw CnLaw.Organization

@[legal_source] def groundsText : LawSource.SourceText :=
  CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 49) "2"
    "注册商标成为其核定使用的商品的通用名称或者没有正当理由连续三年不使用的，任何单位或者个人可以向商标局申请撤销该注册商标。商标局应当自收到申请之日起九个月内做出决定。有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长三个月。"

@[legal_source] def filingText : LawSource.SourceText where
  provision := ⟨.pending "trademark-implementation-2014" "中华人民共和国商标法实施条例", "2014-05-01", 66, "3"⟩
  quotation := "以无正当理由连续3年不使用为由申请撤销注册商标的，应当自该注册商标注册公告之日起满3年后提出申请。"

/-- 通用名称事由独立。连续未使用年数按申请前已核实的连续整年计，
none 表示不明。注册公告后法定申请时点是否已到另核，不以未使用时长替代。 -/
@[legal_model] def grounds (generic filingOpen justCause : FactStatus)
    (unusedYears : Option Nat) : FactStatus :=
  let duration := match unusedYears with
    | none => FactStatus.undetermined
    | some n => FactStatus.ofBool (decide (3 ≤ n))
  generic.or (filingOpen.and (justCause.not.and duration))

@[legal_model] def groundsRule := LegalModel.mk
  { source := groundsText
    supporting := [⟨filingText, .relatedProvision, "仅连续三年不使用事由另核注册公告日起满三年后的申请时点。"⟩]
    methods := [.literal, .systematic]
    conclusion := "已成为通用名称，或申请时点已到且无正当理由连续三年不使用，有本款申请撤销的事由。"
    scopeNote := "只核对首句的申请依据，不判断材料、受理、撤销决定或审查时限。"
    assumptions := ["按申请前连续完整年数核对，满三年已满足时长要求，注册公告后的申请时点按条例另核。"]
    externalFacts := ["通用名称、法定申请时点、正当理由及连续不使用期间，使用证据须考虑经许可的使用。"] }
  grounds

theorem generic_independent (f j : FactStatus) (years : Option Nat) :
    grounds .established f j years = .established := rfl

theorem nonuse_iff (f j : FactStatus) (n : Nat) :
    grounds .negated f j (some n) = .established ↔
      f = .established ∧ j = .negated ∧ 3 ≤ n := by
  by_cases h : 3 ≤ n <;> cases f <;> cases j <;>
    simp [grounds, FactStatus.and, FactStatus.not, FactStatus.or, FactStatus.ofBool, h]

theorem filing_too_early (j : FactStatus) (years : Option Nat) :
    grounds .negated .negated j years = .negated := rfl

theorem with_just_cause (g f : FactStatus) (years : Option Nat) :
    grounds g f .established years = g := by
  cases g <;> cases f <;> rfl

theorem unresolved_nonuse (g : FactStatus) (h : g ≠ .established) :
    grounds g .established .negated none = .undetermined := by
  cases g <;> first | contradiction | rfl

theorem just_cause_pending (n : Nat) (h : 3 ≤ n) :
    grounds .negated .established .undetermined (some n) = .undetermined := by
  simp [grounds, h, FactStatus.ofBool, FactStatus.and, FactStatus.or, FactStatus.not]

@[legal_source] def finalityText : LawSource.SourceText :=
  CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 55) "1"
    "法定期限届满，当事人对商标局做出的撤销注册商标的决定不申请复审或者对商标评审委员会做出的复审决定不向人民法院起诉的，撤销注册商标的决定、复审决定生效。"

/-- 对相应决定按本款核对生效条件。原决定查申请复审，复审决定查向法院起诉。 -/
@[legal_model] def unchallenged (expired challenged : FactStatus) : FactStatus :=
  expired.and challenged.not

@[legal_model] def finalityRule := LegalModel.mk
  { source := finalityText
    methods := [.literal]
    conclusion := "相应法定期限届满且未依法提出相应救济时，本款生效条件成立。"
    scopeNote := "逐份决定查询，不处理复审或诉讼后的结局。"
    externalFacts := ["决定种类、相应法定期限届满及是否依法申请复审或起诉。"] }
  unchallenged

theorem unchallenged_iff (e c : FactStatus) :
    unchallenged e c = .established ↔ e = .established ∧ c = .negated := by
  cases e <;> cases c <;> decide

theorem pending_challenge (e : FactStatus) (h : e ≠ .negated) :
    unchallenged e .undetermined = .undetermined := by
  cases e <;> first | contradiction | rfl

@[legal_source] def terminationText : LawSource.SourceText :=
  CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 55) "2"
    "被撤销的注册商标，由商标局予以公告，该注册商标专用权自公告之日起终止。"

/-- 核对查询日是否已因本次撤销终止。公告日未知用 none，已知尚未公告可直接否定公告事实。 -/
@[legal_model] def terminated (revokedForGoods published : FactStatus)
    (announcement : Option Nat) (day : Nat) : FactStatus :=
  let reached := match announcement with
    | none => FactStatus.undetermined
    | some a => FactStatus.ofBool (decide (a ≤ day))
  revokedForGoods.and (published.and reached)

@[legal_model] def terminationRule := LegalModel.mk
  { source := terminationText
    methods := [.literal]
    conclusion := "本项商品已被撤销，且已公告，专用权自公告当日即终止。"
    scopeNote := "只查本次撤销的权利效果，决定生效日不代替公告日。"
    assumptions := ["日期为同一历法下保序日序号。公告事实及其日期须相容。"]
    externalFacts := ["生效撤销是否涉及所查商品、商标局撤销公告是否发布、公告日及查询日。"] }
  terminated

theorem terminated_iff (r p : FactStatus) (a d : Nat) :
    terminated r p (some a) d = .established ↔
      r = .established ∧ p = .established ∧ a ≤ d := by
  by_cases h : a ≤ d <;> simp [terminated, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem on_announcement (a : Nat) :
    terminated .established .established (some a) a = .established :=
  (terminated_iff _ _ _ _).2 ⟨rfl, rfl, Nat.le_refl _⟩

theorem unpublished_vs_unknown (d : Nat) :
    terminated .established .negated none d = .negated ∧
    terminated .established .established none d = .undetermined := ⟨rfl, rfl⟩

@[legal_source] def invalidityText : LawSource.SourceText :=
  CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 47) "1"
    "依照本法第四十四条、第四十五条的规定宣告无效的注册商标，由商标局予以公告，该注册商标专用权视为自始即不存在。"

/-- 回看原注册期间内任一日，专用权是否因本次宣告而视为自始不存在。 -/
@[legal_model] def voidFromStart (effective inScope : FactStatus) : FactStatus :=
  effective.and inScope

@[legal_model] def invalidityRule := LegalModel.mk
  { source := invalidityText
    methods := [.literal]
    conclusion := "第44、45条项下生效宣告所及的专用权视为自始不存在。"
    scopeNote := "仅核对专用权，执行及履行结果适用第2、3款另核。"
    externalFacts := ["本次宣告无效是否生效及其商品范围。"] }
  voidFromStart

theorem before_announcement (a d : Nat) (h : d < a) :
    voidFromStart .established .established = .established ∧
    terminated .established .established (some a) d = .negated := by
  simp [voidFromStart, terminated, Nat.not_le_of_lt h, FactStatus.ofBool, FactStatus.and]

theorem outside_scope (v p : FactStatus) (a : Option Nat) (d : Nat) :
    voidFromStart v .negated = .negated ∧ terminated .negated p a d = .negated := by
  cases v <;> exact ⟨rfl, rfl⟩

@[legal_source] def priorEffectsText : LawSource.SourceText :=
  CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 47) "2"
    "宣告注册商标无效的决定或者裁定，对宣告无效前人民法院做出并已执行的商标侵权案件的判决、裁定、调解书和工商行政管理部门做出并已执行的商标侵权案件的处理决定以及已经履行的商标转让或者使用许可合同不具有追溯力。但是，因商标注册人的恶意给他人造成的损失，应当给予赔偿。"

@[legal_source] def returnText : LawSource.SourceText :=
  CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 47) "3"
    "依照前款规定不返还商标侵权赔偿金、商标转让费、商标使用费，明显违反公平原则的，应当全部或者部分返还。"

/-- 已生效宣告无效，针对一笔已付转让费或使用费，依次查询合同不受追溯及本款返还义务。 -/
@[legal_model] def contractEffects (performedBefore manifestlyUnfair : FactStatus) :
    FactStatus × FactStatus :=
  (performedBefore, performedBefore.and manifestlyUnfair)

@[legal_model] def returnRule := LegalModel.mk
  { source := returnText
    supporting := [⟨priorEffectsText, .relatedProvision, "本项费用依前款合同不受追溯的规定原应不返还。"⟩]
    methods := [.literal, .systematic]
    conclusion := "宣告无效前已经履行的转让或许可合同不受追溯，但据此不返还相关费用明显违反公平原则时应全部或部分返还。"
    scopeNote := "仅查合同及相应费用。未命中不排除其他请求权。执行结果、恶意致损赔偿及具体返还比例另核。"
    externalFacts := ["合同性质及宣告前履行情况、已付费用和依前款不返还是否明显违反公平原则。"] }
  contractEffects

theorem return_iff (p u : FactStatus) :
    (contractEffects p u).2 = .established ↔ p = .established ∧ u = .established :=
  FactStatus.and_eq_established_iff p u

theorem fairness_independent (u : FactStatus) :
    contractEffects .established u = (.established, u) := by
  cases u <;> rfl

/-! ## NormVerify 规范映射与结构化对照投影 -/

section NormVerifyProjections

open CnLaw.LawSource CnLaw.LegalModel

/-- 本模块 NormVerify 逐款结构化对照切面枚举。 -/
@[legal_model, legal_non_action] inductive CancellationNormClause where
  | art47p2NoRetroText
  | nvA47p1_0
  | nvA47p2_0
  | nvA47p3_0
  | nvA49p1_0
  | nvA49p1_1
  | nvA49p1_2
  | nvA49p2_0
  | nvA49p2_1
  | nvA49p2_2
  | nvA55p1_0
  | nvA55p2_0
  | nvA55p2_1
  deriving DecidableEq, Repr

@[legal_model] def art47p2NoRetroTextModel : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 47) "2" "宣告注册商标无效的决定或者裁定，对宣告无效前人民法院做出并已执行的商标侵权案件的判决、裁定、调解书和工商行政管理部门做出并已执行的商标侵权案件的处理决定以及已经履行的商标转让或者使用许可合同不具有追溯力。").literalModel
    "上游 i_87[0].quote 遗漏第 47 条第 2 款第一句不溯及力主规则，保留未投影逐字原文映射。"
    "保持未投影逐字原文映射，如实反映上游规范抽取边界。"
    [.art47p2NoRetroText]

@[legal_model] def art47p2NoRetroTextMapping : EnumerationMapping art47p2NoRetroTextModel :=
  art47p2NoRetroTextModel.mapSingleExplicit "宣告注册商标无效的决定或者裁定，对宣告无效前人民法院做出并已执行的商标侵权案件的判决、裁定、调解书和工商行政管理部门做出并已执行的商标侵权案件的处理决定以及已经履行的商标转让或者使用许可合同不具有追溯力。" [.art47p2NoRetroText]

@[legal_model] def nvA47p1_0Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 47) "1" "依照本法第四十四条、第四十五条的规定宣告无效的注册商标，由商标局予以公告，该注册商标专用权视为自始即不存在。").literalModel
    "第 47 条第 1 款 NormVerify 逐款结构化对照模型（i_86[0]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_86[0]。"
    [.nvA47p1_0]

@[legal_model] def nvA47p1_0Mapping : EnumerationMapping nvA47p1_0Model :=
  nvA47p1_0Model.mapSingleExplicit "依照本法第四十四条、第四十五条的规定宣告无效的注册商标，由商标局予以公告，该注册商标专用权视为自始即不存在。" [.nvA47p1_0]

@[norm_projection] def nvA47p1_0Projection : EnumerationProjection nvA47p1_0Model :=
  EnumerationProjection.statement .effect "商标局"
    (nvA47p1_0Mapping.decodeExact "宣告无效的注册商标予以公告，该注册商标专用权视为自始即不存在" "依照本法第四十四条、第四十五条的规定宣告无效的注册商标，由商标局予以公告，该注册商标专用权视为自始即不存在。")
    (prerequisites := ["依照本法第四十四条、第四十五条的规定宣告无效的注册商标"])
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA47p2_0Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 47) "2" "但是，因商标注册人的恶意给他人造成的损失，应当给予赔偿。").literalModel
    "第 47 条第 2 款 NormVerify 逐款结构化对照模型（i_87[0]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_87[0]。"
    [.nvA47p2_0]

@[legal_model] def nvA47p2_0Mapping : EnumerationMapping nvA47p2_0Model :=
  nvA47p2_0Model.mapSingleExplicit "但是，因商标注册人的恶意给他人造成的损失，应当给予赔偿。" [.nvA47p2_0]

@[norm_projection] def nvA47p2_0Projection : EnumerationProjection nvA47p2_0Model :=
  EnumerationProjection.statement .penalty "商标注册人"
    (nvA47p2_0Mapping.decodeExact "赔偿因恶意给他人造成的损失" "但是，因商标注册人的恶意给他人造成的损失，应当给予赔偿。")
    (prerequisites := ["因商标注册人的恶意给他人造成损失"])
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA47p3_0Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 47) "3" "依照前款规定不返还商标侵权赔偿金、商标转让费、商标使用费，明显违反公平原则的，应当全部或者部分返还。").literalModel
    "第 47 条第 3 款 NormVerify 逐款结构化对照模型（i_88[0]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_88[0]。"
    [.nvA47p3_0]

@[legal_model] def nvA47p3_0Mapping : EnumerationMapping nvA47p3_0Model :=
  nvA47p3_0Model.mapSingleExplicit "依照前款规定不返还商标侵权赔偿金、商标转让费、商标使用费，明显违反公平原则的，应当全部或者部分返还。" [.nvA47p3_0]

@[norm_projection] def nvA47p3_0Projection : EnumerationProjection nvA47p3_0Model :=
  EnumerationProjection.statement .duty "依照前款规定不返还商标侵权赔偿金、商标转让费、商标使用费的一方"
    (nvA47p3_0Mapping.decodeExact "应当全部或者部分返还" "依照前款规定不返还商标侵权赔偿金、商标转让费、商标使用费，明显违反公平原则的，应当全部或者部分返还。")
    (prerequisites := ["不返还商标侵权赔偿金、商标转让费、商标使用费", "明显违反公平原则"])
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA49p1_0Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 49) "1" "商标注册人在使用注册商标的过程中，自行改变注册商标、注册人名义、地址或者其他注册事项的，由地方工商行政管理部门责令限期改正；期满不改正的，由商标局撤销其注册商标。").literalModel
    "第 49 条第 1 款 NormVerify 逐款结构化对照模型（i_90[0]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_90[0]。"
    [.nvA49p1_0]

@[legal_model] def nvA49p1_0Mapping : EnumerationMapping nvA49p1_0Model :=
  nvA49p1_0Model.mapSingleExplicit "商标注册人在使用注册商标的过程中，自行改变注册商标、注册人名义、地址或者其他注册事项的" [.nvA49p1_0]

@[norm_projection] def nvA49p1_0Projection : EnumerationProjection nvA49p1_0Model :=
  EnumerationProjection.statement .duty "商标注册人"
    (nvA49p1_0Mapping.decodeExact "不得自行改变注册商标、注册人名义、地址或者其他注册事项" "商标注册人在使用注册商标的过程中，自行改变注册商标、注册人名义、地址或者其他注册事项的")
    (prerequisites := ["在使用注册商标的过程中"])
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA49p1_1Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 49) "1" "由地方工商行政管理部门责令限期改正").literalModel
    "第 49 条第 1 款 NormVerify 逐款结构化对照模型（i_90[1]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_90[1]。"
    [.nvA49p1_1]

@[legal_model] def nvA49p1_1Mapping : EnumerationMapping nvA49p1_1Model :=
  nvA49p1_1Model.mapSingleExplicit "由地方工商行政管理部门责令限期改正" [.nvA49p1_1]

@[norm_projection] def nvA49p1_1Projection : EnumerationProjection nvA49p1_1Model :=
  EnumerationProjection.statement .authority "地方工商行政管理部门"
    (nvA49p1_1Mapping.decodeExact "责令限期改正" "由地方工商行政管理部门责令限期改正")
    (prerequisites := ["商标注册人自行改变注册商标、注册人名义、地址或者其他注册事项"])
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA49p1_2Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 49) "1" "期满不改正的，由商标局撤销其注册商标。").literalModel
    "第 49 条第 1 款 NormVerify 逐款结构化对照模型（i_90[2]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_90[2]。"
    [.nvA49p1_2]

@[legal_model] def nvA49p1_2Mapping : EnumerationMapping nvA49p1_2Model :=
  nvA49p1_2Model.mapSingleExplicit "期满不改正的，由商标局撤销其注册商标。" [.nvA49p1_2]

@[norm_projection] def nvA49p1_2Projection : EnumerationProjection nvA49p1_2Model :=
  EnumerationProjection.statement .authority "商标局"
    (nvA49p1_2Mapping.decodeExact "撤销其注册商标" "期满不改正的，由商标局撤销其注册商标。")
    (prerequisites := ["期满不改正"])
    (proceduralTiming := some "期满不改正的")
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA49p2_0Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 49) "2" "注册商标成为其核定使用的商品的通用名称或者没有正当理由连续三年不使用的，任何单位或者个人可以向商标局申请撤销该注册商标。").literalModel
    "第 49 条第 2 款 NormVerify 逐款结构化对照模型（i_91[0]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_91[0]。"
    [.nvA49p2_0]

@[legal_model] def nvA49p2_0Mapping : EnumerationMapping nvA49p2_0Model :=
  nvA49p2_0Model.mapSingleExplicit "注册商标成为其核定使用的商品的通用名称或者没有正当理由连续三年不使用的，任何单位或者个人可以向商标局申请撤销该注册商标。" [.nvA49p2_0]

@[norm_projection] def nvA49p2_0Projection : EnumerationProjection nvA49p2_0Model :=
  EnumerationProjection.statement .permission "任何单位或者个人"
    (nvA49p2_0Mapping.decodeExact "向商标局申请撤销该注册商标" "注册商标成为其核定使用的商品的通用名称或者没有正当理由连续三年不使用的，任何单位或者个人可以向商标局申请撤销该注册商标。")
    (prerequisites := ["注册商标成为其核定使用的商品的通用名称或者没有正当理由连续三年不使用"])
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA49p2_1Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 49) "2" "商标局应当自收到申请之日起九个月内做出决定。").literalModel
    "第 49 条第 2 款 NormVerify 逐款结构化对照模型（i_91[1]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_91[1]。"
    [.nvA49p2_1]

@[legal_model] def nvA49p2_1Mapping : EnumerationMapping nvA49p2_1Model :=
  nvA49p2_1Model.mapSingleExplicit "商标局应当自收到申请之日起九个月内做出决定。" [.nvA49p2_1]

@[norm_projection] def nvA49p2_1Projection : EnumerationProjection nvA49p2_1Model :=
  EnumerationProjection.statement .procedure "商标局"
    (nvA49p2_1Mapping.decodeExact "自收到申请之日起九个月内做出决定" "商标局应当自收到申请之日起九个月内做出决定。")
    (prerequisites := ["收到撤销申请"])
    (proceduralTiming := some "自收到申请之日起九个月内")
    (quantityConstraint := some "九个月")
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA49p2_2Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 49) "2" "有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长三个月。").literalModel
    "第 49 条第 2 款 NormVerify 逐款结构化对照模型（i_91[2]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_91[2]。"
    [.nvA49p2_2]

@[legal_model] def nvA49p2_2Mapping : EnumerationMapping nvA49p2_2Model :=
  nvA49p2_2Model.mapSingleExplicit "有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长三个月。" [.nvA49p2_2]

@[norm_projection] def nvA49p2_2Projection : EnumerationProjection nvA49p2_2Model :=
  EnumerationProjection.statement .procedure "商标局"
    (nvA49p2_2Mapping.decodeExact "经国务院工商行政管理部门批准，可以延长三个月" "有特殊情况需要延长的，经国务院工商行政管理部门批准，可以延长三个月。")
    (prerequisites := ["有特殊情况需要延长"])
    (quantityConstraint := some "三个月")
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA55p1_0Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 55) "1" "法定期限届满，当事人对商标局做出的撤销注册商标的决定不申请复审或者对商标评审委员会做出的复审决定不向人民法院起诉的，撤销注册商标的决定、复审决定生效。").literalModel
    "第 55 条第 1 款 NormVerify 逐款结构化对照模型（i_97[0]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_97[0]。"
    [.nvA55p1_0]

@[legal_model] def nvA55p1_0Mapping : EnumerationMapping nvA55p1_0Model :=
  nvA55p1_0Model.mapSingleExplicit "法定期限届满，当事人对商标局做出的撤销注册商标的决定不申请复审或者对商标评审委员会做出的复审决定不向人民法院起诉的，撤销注册商标的决定、复审决定生效。" [.nvA55p1_0]

@[norm_projection] def nvA55p1_0Projection : EnumerationProjection nvA55p1_0Model :=
  EnumerationProjection.statement .effect "商标局、商标评审委员会"
    (nvA55p1_0Mapping.decodeExact "撤销注册商标的决定、复审决定生效" "法定期限届满，当事人对商标局做出的撤销注册商标的决定不申请复审或者对商标评审委员会做出的复审决定不向人民法院起诉的，撤销注册商标的决定、复审决定生效。")
    (prerequisites := ["法定期限届满，当事人对商标局做出的撤销注册商标的决定不申请复审或者对商标评审委员会做出的复审决定不向人民法院起诉"])
    (proceduralTiming := some "法定期限届满")
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA55p2_0Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 55) "2" "被撤销的注册商标，由商标局予以公告").literalModel
    "第 55 条第 2 款 NormVerify 逐款结构化对照模型（i_98[0]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_98[0]。"
    [.nvA55p2_0]

@[legal_model] def nvA55p2_0Mapping : EnumerationMapping nvA55p2_0Model :=
  nvA55p2_0Model.mapSingleExplicit "被撤销的注册商标，由商标局予以公告" [.nvA55p2_0]

@[norm_projection] def nvA55p2_0Projection : EnumerationProjection nvA55p2_0Model :=
  EnumerationProjection.statement .procedure "商标局"
    (nvA55p2_0Mapping.decodeExact "予以公告" "被撤销的注册商标，由商标局予以公告")
    (prerequisites := ["注册商标被撤销"])
    (wrongActors := ["地方人民政府"])

@[legal_model] def nvA55p2_1Model : LegalModel (List CancellationNormClause) :=
  (CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 (.ordinary 55) "2" "该注册商标专用权自公告之日起终止。").literalModel
    "第 55 条第 2 款 NormVerify 逐款结构化对照模型（i_98[1]）。"
    "对应 CnLawNational.N.CivilCommercial.S002.i_98[1]。"
    [.nvA55p2_1]

@[legal_model] def nvA55p2_1Mapping : EnumerationMapping nvA55p2_1Model :=
  nvA55p2_1Model.mapSingleExplicit "该注册商标专用权自公告之日起终止。" [.nvA55p2_1]

@[norm_projection] def nvA55p2_1Projection : EnumerationProjection nvA55p2_1Model :=
  EnumerationProjection.statement .effect "注册商标专用权"
    (nvA55p2_1Mapping.decodeExact "自公告之日起终止" "该注册商标专用权自公告之日起终止。")
    (prerequisites := ["注册商标被撤销并公告"])
    (proceduralTiming := some "自公告之日起")
    (wrongActors := ["地方人民政府"])

end NormVerifyProjections

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.TrademarkCancellation
