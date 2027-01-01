import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国体育法》第一百一十二条：违规舞弊责任与赛事赌博查处

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百一十二条：

运动员、教练员、裁判员违反本法规定，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的，由体育组织按照有关规定给予处理；情节严重、社会影响恶劣的，由县级以上人民政府体育行政部门纳入限制、禁止参加竞技体育活动名单；有违法所得的，没收违法所得，并处一万元以上十万元以下的罚款。

利用体育赛事从事赌博活动的，由公安机关依法查处。

普通处理、名单、没收并处罚款共用主体和违规行为。名单还要求情节严重且社会影响恶劣。
没收并处罚款要求有违法所得。是否履行与应否处理分开记录。赛事赌博由公安机关依法查处。
-/

namespace CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability

open CnLaw CnLaw.Organization
open CnLaw.Semantics.FixedFine

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 112, "1"⟩
  quotation := "运动员、教练员、裁判员违反本法规定，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的，由体育组织按照有关规定给予处理；情节严重、社会影响恶劣的，由县级以上人民政府体育行政部门纳入限制、禁止参加竞技体育活动名单；有违法所得的，没收违法所得，并处一万元以上十万元以下的罚款。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 112, "2"⟩
  quotation := "利用体育赛事从事赌博活动的，由公安机关依法查处。"

@[legal_model] structure MisconductFacts where
  /-- 系运动员、教练员或裁判员。 -/
  athleteCoachOrReferee : FactStatus
  /-- 违反本法规定。 -/
  violatesSportsLaw : FactStatus
  /-- 有违反体育道德和体育赛事规则、弄虚作假、营私舞弊等行为。 -/
  commitsMisconduct : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112OrdinaryDuty :
    LegalModel (MisconductFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     conclusion := "所列人员违反本法规定且有本款所列行为，应由体育组织按照有关规定给予处理。"
     scopeNote := "不以严重程度、社会影响、违法所得或已经处理为条件。"
     externalFacts := ["人员身份、违反本法规定及违规舞弊等行为。"] },
   fun f => f.athleteCoachOrReferee.and (f.violatesSportsLaw.and f.commitsMisconduct)⟩

theorem art112_ordinary_duty_iff (f : MisconductFacts) :
    art112OrdinaryDuty.expected f = .established ↔
      f.athleteCoachOrReferee = .established ∧
      (f.violatesSportsLaw = .established ∧ f.commitsMisconduct = .established) := by
  unfold art112OrdinaryDuty
  simp only [FactStatus.and_eq_established_iff]

theorem art112_ordinary_duty_negated_iff (f : MisconductFacts) :
    art112OrdinaryDuty.expected f = .negated ↔
      f.athleteCoachOrReferee = .negated ∨
      (f.violatesSportsLaw = .negated ∨ f.commitsMisconduct = .negated) := by
  unfold art112OrdinaryDuty
  simp only [FactStatus.and_eq_negated_iff]

theorem art112_ordinary_duty_edges :
    art112OrdinaryDuty.expected ⟨.established, .established, .established⟩ = .established ∧
    art112OrdinaryDuty.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art112OrdinaryDuty.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art112OrdinaryDuty.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art112OrdinaryDuty.expected ⟨.undetermined, .established, .undetermined⟩ = .undetermined ∧
    art112OrdinaryDuty.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by decide

@[legal_model] structure MisconductLiabilityFacts where
  /-- 同一违规事件。 -/
  conduct : MisconductFacts
  /-- 已由体育组织依规定处理。 -/
  handledBySportsOrganization : FactStatus
  /-- 情节严重。 -/
  serious : FactStatus
  /-- 社会影响恶劣。 -/
  adverseSocialImpact : FactStatus
  /-- 已由县级以上人民政府体育行政部门纳入限制、禁止参加竞技体育活动名单。 -/
  listedBySportsAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112MisconductLiability :
    LegalModel (MisconductLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     conclusion := "普通处理适用且体育组织已依规处理。"
     scopeNote := "单独检查普通处理的履行，不要求纳入名单。"
     externalFacts := ["同一事件的主体、违规事实与体育组织处理事实。"] },
   fun f => (art112OrdinaryDuty.expected f.conduct).and f.handledBySportsOrganization⟩

theorem art112_misconduct_liability_iff (f : MisconductLiabilityFacts) :
    art112MisconductLiability.expected f = .established ↔
      art112OrdinaryDuty.expected f.conduct = .established ∧
      f.handledBySportsOrganization = .established := by
  unfold art112MisconductLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art112_misconduct_liability_negated_iff (f : MisconductLiabilityFacts) :
    art112MisconductLiability.expected f = .negated ↔
      art112OrdinaryDuty.expected f.conduct = .negated ∨
      f.handledBySportsOrganization = .negated := by
  unfold art112MisconductLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art112_misconduct_liability_edges :
    art112MisconductLiability.expected ⟨⟨.established, .established, .established⟩, .established, .negated, .negated, .negated⟩ = .established ∧
    art112MisconductLiability.expected ⟨⟨.established, .established, .established⟩, .established, .undetermined, .negated, .negated⟩ = .established ∧
    art112MisconductLiability.expected ⟨⟨.established, .established, .established⟩, .established, .established, .negated, .negated⟩ = .established ∧
    art112MisconductLiability.expected ⟨⟨.established, .established, .established⟩, .established, .established, .established, .negated⟩ = .established ∧
    art112MisconductLiability.expected ⟨⟨.established, .established, .established⟩, .established, .established, .established, .established⟩ = .established ∧
    art112MisconductLiability.expected ⟨⟨.established, .established, .established⟩, .negated, .established, .established, .established⟩ = .negated ∧
    art112MisconductLiability.expected ⟨⟨.established, .established, .established⟩, .established, .undetermined, .established, .negated⟩ = .established ∧
    art112MisconductLiability.expected ⟨⟨.established, .established, .established⟩, .established, .established, .undetermined, .negated⟩ = .established ∧
    art112MisconductLiability.expected ⟨⟨.negated, .established, .established⟩, .established, .established, .established, .established⟩ = .negated ∧
    art112MisconductLiability.expected ⟨⟨.established, .negated, .established⟩, .established, .established, .established, .established⟩ = .negated ∧
    art112MisconductLiability.expected ⟨⟨.established, .established, .negated⟩, .established, .established, .established, .established⟩ = .negated := by decide

@[legal_model] def art112ListingDuty :
    LegalModel (MisconductLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     conclusion := "符合普通处理的前提，且情节严重、社会影响恶劣，应由县级以上人民政府体育行政部门纳入法定名单。"
     scopeNote := "不以普通处理已落实为前提。情节严重与社会影响恶劣须分别查明。"
     externalFacts := ["主体、违规事实、情节严重性和社会影响。"] },
   fun f => (art112OrdinaryDuty.expected f.conduct).and (f.serious.and f.adverseSocialImpact)⟩

theorem art112_listing_duty_iff (f : MisconductLiabilityFacts) :
    art112ListingDuty.expected f = .established ↔
      art112OrdinaryDuty.expected f.conduct = .established ∧
      (f.serious = .established ∧ f.adverseSocialImpact = .established) := by
  unfold art112ListingDuty
  simp only [FactStatus.and_eq_established_iff]

theorem art112_listing_duty_negated_iff (f : MisconductLiabilityFacts) :
    art112ListingDuty.expected f = .negated ↔
      art112OrdinaryDuty.expected f.conduct = .negated ∨
      (f.serious = .negated ∨ f.adverseSocialImpact = .negated) := by
  unfold art112ListingDuty
  simp only [FactStatus.and_eq_negated_iff]

theorem art112_listing_duty_edges :
    art112ListingDuty.expected ⟨⟨.established, .established, .established⟩, .established, .negated, .negated, .negated⟩ = .negated ∧
    art112ListingDuty.expected ⟨⟨.established, .established, .established⟩, .established, .undetermined, .negated, .negated⟩ = .negated ∧
    art112ListingDuty.expected ⟨⟨.established, .established, .established⟩, .established, .established, .negated, .negated⟩ = .negated ∧
    art112ListingDuty.expected ⟨⟨.established, .established, .established⟩, .established, .established, .established, .negated⟩ = .established ∧
    art112ListingDuty.expected ⟨⟨.established, .established, .established⟩, .established, .established, .established, .established⟩ = .established ∧
    art112ListingDuty.expected ⟨⟨.established, .established, .established⟩, .negated, .established, .established, .established⟩ = .established ∧
    art112ListingDuty.expected ⟨⟨.established, .established, .established⟩, .established, .undetermined, .established, .negated⟩ = .undetermined ∧
    art112ListingDuty.expected ⟨⟨.established, .established, .established⟩, .established, .established, .undetermined, .negated⟩ = .undetermined ∧
    art112ListingDuty.expected ⟨⟨.negated, .established, .established⟩, .established, .established, .established, .established⟩ = .negated ∧
    art112ListingDuty.expected ⟨⟨.established, .negated, .established⟩, .established, .established, .established, .established⟩ = .negated ∧
    art112ListingDuty.expected ⟨⟨.established, .established, .negated⟩, .established, .established, .established, .established⟩ = .negated := by decide

@[legal_model] def art112ListingPerformed :
    LegalModel (MisconductLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     conclusion := "符合纳入名单条件，且已由法定机关纳入名单。"
     scopeNote := "与应否列入对照才能区分无需列入与应列未列。"
     externalFacts := ["名单适用事实与法定机关的实际列入情况。"] },
   fun f => (art112ListingDuty.expected f).and f.listedBySportsAuthority⟩

theorem art112_listing_performed_iff (f : MisconductLiabilityFacts) :
    art112ListingPerformed.expected f = .established ↔
      art112ListingDuty.expected f = .established ∧
      f.listedBySportsAuthority = .established := by
  unfold art112ListingPerformed
  simp only [FactStatus.and_eq_established_iff]

theorem art112_listing_performed_negated_iff (f : MisconductLiabilityFacts) :
    art112ListingPerformed.expected f = .negated ↔
      art112ListingDuty.expected f = .negated ∨
      f.listedBySportsAuthority = .negated := by
  unfold art112ListingPerformed
  simp only [FactStatus.and_eq_negated_iff]

theorem art112_listing_performed_edges :
    art112ListingPerformed.expected ⟨⟨.established, .established, .established⟩, .established, .negated, .negated, .negated⟩ = .negated ∧
    art112ListingPerformed.expected ⟨⟨.established, .established, .established⟩, .established, .undetermined, .negated, .negated⟩ = .negated ∧
    art112ListingPerformed.expected ⟨⟨.established, .established, .established⟩, .established, .established, .negated, .negated⟩ = .negated ∧
    art112ListingPerformed.expected ⟨⟨.established, .established, .established⟩, .established, .established, .established, .negated⟩ = .negated ∧
    art112ListingPerformed.expected ⟨⟨.established, .established, .established⟩, .established, .established, .established, .established⟩ = .established ∧
    art112ListingPerformed.expected ⟨⟨.established, .established, .established⟩, .negated, .established, .established, .established⟩ = .established ∧
    art112ListingPerformed.expected ⟨⟨.established, .established, .established⟩, .established, .undetermined, .established, .negated⟩ = .negated ∧
    art112ListingPerformed.expected ⟨⟨.established, .established, .established⟩, .established, .established, .undetermined, .negated⟩ = .negated ∧
    art112ListingPerformed.expected ⟨⟨.negated, .established, .established⟩, .established, .established, .established, .established⟩ = .negated ∧
    art112ListingPerformed.expected ⟨⟨.established, .negated, .established⟩, .established, .established, .established, .established⟩ = .negated ∧
    art112ListingPerformed.expected ⟨⟨.established, .established, .negated⟩, .established, .established, .established, .established⟩ = .negated := by decide

theorem art112_ordinary_independent (f : MisconductLiabilityFacts)
    (serious impact listed : FactStatus) :
    art112MisconductLiability.expected { f with
      serious := serious
      adverseSocialImpact := impact
      listedBySportsAuthority := listed } = art112MisconductLiability.expected f := rfl

@[legal_model] structure PenaltyFacts where
  /-- 同一主体与违规行为。 -/
  conduct : MisconductFacts
  /-- 该行为有违法所得。 -/
  proceeds : FactStatus
  /-- 已没收违法所得。 -/
  confiscated : FactStatus
  /-- 已查明的罚款金额，单位为分。零表示未罚，金额未知时不以零代替。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art112PenaltyDuty :
    LegalModel (PenaltyFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     conclusion := "对本款所列人员及行为，有违法所得的，没收违法所得并处一万元以上十万元以下罚款。"
     scopeNote := "有违法所得这一条件独立于情节严重及社会影响。"
     externalFacts := ["主体、违规事实与该行为是否有违法所得。"] },
   fun f => (art112OrdinaryDuty.expected f.conduct).and f.proceeds⟩

theorem art112_penalty_duty_iff (f : PenaltyFacts) :
    art112PenaltyDuty.expected f = .established ↔
      art112OrdinaryDuty.expected f.conduct = .established ∧
      f.proceeds = .established := by
  unfold art112PenaltyDuty
  simp only [FactStatus.and_eq_established_iff]

theorem art112_penalty_duty_negated_iff (f : PenaltyFacts) :
    art112PenaltyDuty.expected f = .negated ↔
      art112OrdinaryDuty.expected f.conduct = .negated ∨
      f.proceeds = .negated := by
  unfold art112PenaltyDuty
  simp only [FactStatus.and_eq_negated_iff]

theorem art112_penalty_duty_edges :
    art112PenaltyDuty.expected ⟨⟨.established, .established, .established⟩, .established, .negated, 0⟩ = .established ∧
    art112PenaltyDuty.expected ⟨⟨.negated, .established, .established⟩, .established, .negated, 0⟩ = .negated ∧
    art112PenaltyDuty.expected ⟨⟨.established, .established, .negated⟩, .established, .negated, 0⟩ = .negated ∧
    art112PenaltyDuty.expected ⟨⟨.established, .negated, .established⟩, .established, .negated, 0⟩ = .negated ∧
    art112PenaltyDuty.expected ⟨⟨.established, .established, .established⟩, .negated, .negated, 0⟩ = .negated ∧
    art112PenaltyDuty.expected ⟨⟨.established, .established, .established⟩, .undetermined, .negated, 0⟩ = .undetermined ∧
    art112PenaltyDuty.expected ⟨⟨.established, .established, .undetermined⟩, .established, .negated, 0⟩ = .undetermined := by decide

@[legal_model] def art112Penalty :
    LegalModel (PenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     conclusion := "对有违法所得且符合本款主体及行为要求者，分别核验没收和罚款区间。"
     scopeNote := "两项均应实施。第一分量为适用且已没收，第二分量为适用且已罚并在法定范围内。"
     assumptions := ["按分核对两端，金额已知。零表示没有处罚款。"]
     externalFacts := ["同一违规行为、违法所得、没收情况及罚款金额。"] },
   fun f =>
     ((art112PenaltyDuty.expected f).and f.confiscated,
      (art112PenaltyDuty.expected f).and (.ofBool (accepts (.band false 10000 100000) f.fineFen)))⟩

@[legal_auxiliary "converts fine band acceptance to fen interval"]
private theorem accepts_art112 (n : Nat) :
    accepts (.band false 10000 100000) n = true ↔
      0 < n ∧ 1000000 ≤ n ∧ n ≤ 10000000 := by
  rw [accepts_band]
  constructor
  · rintro (hzero | ⟨hlo, hhi⟩)
    · exact False.elim (Bool.false_ne_true hzero.2)
    · exact ⟨by omega, by omega, hhi⟩
  · rintro ⟨_, hlo, hhi⟩
    exact Or.inr ⟨by omega, hhi⟩

theorem art112_penalty_iff (f : PenaltyFacts) :
    ((art112Penalty.expected f).1 = .established ↔
       art112PenaltyDuty.expected f = .established ∧ f.confiscated = .established) ∧
    ((art112Penalty.expected f).2 = .established ↔
       art112PenaltyDuty.expected f = .established ∧ 0 < f.fineFen ∧
       1000000 ≤ f.fineFen ∧ f.fineFen ≤ 10000000) := by
  unfold art112Penalty
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    accepts_art112, and_self]

theorem art112_penalty_negated_iff (f : PenaltyFacts) :
    ((art112Penalty.expected f).1 = .negated ↔
       art112PenaltyDuty.expected f = .negated ∨ f.confiscated = .negated) ∧
    ((art112Penalty.expected f).2 = .negated ↔
       art112PenaltyDuty.expected f = .negated ∨ f.fineFen < 1000000 ∨ 10000000 < f.fineFen) := by
  have hb : accepts (.band false 10000 100000) f.fineFen = false ↔
      f.fineFen < 1000000 ∨ 10000000 < f.fineFen := by
    rw [← Bool.not_eq_true, accepts_art112]
    omega
  unfold art112Penalty
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff, hb, and_self]

theorem art112_penalty_edges :
    art112Penalty.expected ⟨⟨.established, .established, .established⟩, .established, .established, 0⟩ = (.established, .negated) ∧
    art112Penalty.expected ⟨⟨.established, .established, .established⟩, .established, .established, 999999⟩ = (.established, .negated) ∧
    art112Penalty.expected ⟨⟨.established, .established, .established⟩, .established, .established, 1000000⟩ = (.established, .established) ∧
    art112Penalty.expected ⟨⟨.established, .established, .established⟩, .established, .established, 10000000⟩ = (.established, .established) ∧
    art112Penalty.expected ⟨⟨.established, .established, .established⟩, .established, .established, 10000001⟩ = (.established, .negated) ∧
    art112Penalty.expected ⟨⟨.negated, .established, .established⟩, .established, .established, 5000000⟩ = (.negated, .negated) ∧
    art112Penalty.expected ⟨⟨.established, .negated, .established⟩, .established, .established, 5000000⟩ = (.negated, .negated) ∧
    art112Penalty.expected ⟨⟨.established, .established, .negated⟩, .established, .established, 5000000⟩ = (.negated, .negated) ∧
    art112Penalty.expected ⟨⟨.established, .established, .established⟩, .negated, .established, 5000000⟩ = (.negated, .negated) ∧
    art112Penalty.expected ⟨⟨.established, .established, .established⟩, .established, .negated, 5000000⟩ = (.negated, .established) ∧
    art112Penalty.expected ⟨⟨.established, .established, .established⟩, .undetermined, .established, 5000000⟩ = (.undetermined, .undetermined) := by decide

@[legal_model] structure GamblingLiabilityFacts where
  /-- 利用体育赛事从事赌博活动。 -/
  usesSportsEventsForGambling : FactStatus
  /-- 由公安机关依法查处。 -/
  publicSecurityInvestigatesPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112GamblingLiability :
    LegalModel (GamblingLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph2Text
     methods := [.literal]
     conclusion := "利用体育赛事从事赌博活动 ∧ 由公安机关依法查处的，属于本款适用且已依法查处的情形。"
     scopeNote := "利用体育赛事赌博即应由公安机关依法查处。此处核对履行，利用体育赛事赌博与公安机关查处的认定由外部事实或有权解释核定。"
     externalFacts := ["是否利用体育赛事从事赌博活动，是否由公安机关依法查处。"] },
   fun f =>
     f.usesSportsEventsForGambling.and
       f.publicSecurityInvestigatesPerLaw⟩

theorem art112_gambling_liability_iff (f : GamblingLiabilityFacts) :
    art112GamblingLiability.expected f = .established ↔
      (f.usesSportsEventsForGambling = .established ∧
        f.publicSecurityInvestigatesPerLaw = .established) := by
  unfold art112GamblingLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art112_gambling_liability_negated_iff (f : GamblingLiabilityFacts) :
    art112GamblingLiability.expected f = .negated ↔
      (f.usesSportsEventsForGambling = .negated ∨
        f.publicSecurityInvestigatesPerLaw = .negated) := by
  unfold art112GamblingLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art112_gambling_liability_edges :
    art112GamblingLiability.expected ⟨.established, .established⟩ = .established ∧
    art112GamblingLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art112GamblingLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art112GamblingLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

example :
    [art112OrdinaryDuty.reading.source,
     art112MisconductLiability.reading.source,
     art112ListingDuty.reading.source,
     art112ListingPerformed.reading.source,
     art112PenaltyDuty.reading.source,
     art112Penalty.reading.source,
     art112GamblingLiability.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(112, "1"), (112, "1"), (112, "1"), (112, "1"), (112, "1"), (112, "1"), (112, "2")] := rfl

end CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability
