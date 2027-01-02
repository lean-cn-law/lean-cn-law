import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十九条：违反监督管理规定的处罚与撤销缓刑、假释、收监处理

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十九条：

社区矫正对象在社区矫正期间有违反监督管理规定行为的，由公安机关依照《中华人民共和国治安管理处罚法》的规定给予处罚；具有撤销缓刑、假释或者暂予监外执行收监情形的，应当依法作出处理。

本模块核验第59条的两组要件：
治安处罚：在社区矫正期间有违反监督管理规定行为 ∧ 由公安机关依照《中华人民共和国治安管理处罚法》的规定给予处罚 → 第59条第一句要求成立；
撤销缓刑、假释、收监处理：具有撤销缓刑、假释或者暂予监外执行收监情形 ∧ 应当依法作出处理 → 第59条第二句要求成立。
“违反监督管理规定行为”“《中华人民共和国治安管理处罚法》的规定”“撤销缓刑、假释或者暂予监外执行收监情形”“依法作出处理”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.ViolationSanctions

open CnLaw CnLaw.Organization

/-! ## 一、第59条第一句：公安机关依照治安管理处罚法给予处罚 -/

@[legal_model] structure PublicSecurityPenaltyFacts where
  /-- 在社区矫正期间有违反监督管理规定行为。 -/
  violatesSupervisionManagementDuringCorrection : FactStatus
  /-- 由公安机关依照《中华人民共和国治安管理处罚法》的规定给予处罚。 -/
  publicSecurityOrganPenalizesAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59PublicSecurityPenalty :
    LegalModel (PublicSecurityPenaltyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 59 "1"
       "社区矫正对象在社区矫正期间有违反监督管理规定行为的，由公安机关依照《中华人民共和国治安管理处罚法》的规定给予处罚"
     methods := [.literal]
     conclusion := "在社区矫正期间有违反监督管理规定行为 ∧ 由公安机关依照《中华人民共和国治安管理处罚法》的规定给予处罚的，第59条第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第59条第一句治安处罚的二要件：“违反监督管理规定行为”“依照《中华人民共和国治安管理处罚法》的规定”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否在社区矫正期间有违反监督管理规定行为，是否由公安机关依照《中华人民共和国治安管理处罚法》的规定给予处罚。"] },
   fun f =>
     f.violatesSupervisionManagementDuringCorrection.and
       f.publicSecurityOrganPenalizesAccordingToLaw⟩

theorem art59_public_security_penalty_iff (f : PublicSecurityPenaltyFacts) :
    art59PublicSecurityPenalty.expected f = .established ↔
      (f.violatesSupervisionManagementDuringCorrection = .established ∧
        f.publicSecurityOrganPenalizesAccordingToLaw = .established) := by
  unfold art59PublicSecurityPenalty
  simp only [FactStatus.and_eq_established_iff]

theorem art59_public_security_penalty_negated_iff (f : PublicSecurityPenaltyFacts) :
    art59PublicSecurityPenalty.expected f = .negated ↔
      (f.violatesSupervisionManagementDuringCorrection = .negated ∨
        f.publicSecurityOrganPenalizesAccordingToLaw = .negated) := by
  unfold art59PublicSecurityPenalty
  simp only [FactStatus.and_eq_negated_iff]

theorem art59_public_security_penalty_edges :
    art59PublicSecurityPenalty.expected ⟨.established, .established⟩ = .established ∧
    art59PublicSecurityPenalty.expected ⟨.negated, .established⟩ = .negated ∧
    art59PublicSecurityPenalty.expected ⟨.established, .negated⟩ = .negated ∧
    art59PublicSecurityPenalty.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第59条第二句：撤销缓刑、假释或者暂予监外执行收监处理 -/

@[legal_model] structure RevocationOrReincarcerationFacts where
  /-- 具有撤销缓刑、假释或者暂予监外执行收监情形。 -/
  hasRevocationOrReincarcerationCircumstance : FactStatus
  /-- 应当依法作出处理。 -/
  handlesAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59RevocationOrReincarceration :
    LegalModel (RevocationOrReincarcerationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 59 "1"
       "具有撤销缓刑、假释或者暂予监外执行收监情形的，应当依法作出处理。"
     methods := [.literal]
     conclusion := "具有撤销缓刑、假释或者暂予监外执行收监情形 ∧ 依法作出处理的，第59条第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第59条第二句撤销缓刑、假释、收监处理的二要件：“撤销缓刑、假释或者暂予监外执行收监情形”“依法作出处理”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否具有撤销缓刑、假释或者暂予监外执行收监情形，是否依法作出处理。"] },
   fun f =>
     f.hasRevocationOrReincarcerationCircumstance.and
       f.handlesAccordingToLaw⟩

theorem art59_revocation_or_reincarceration_iff (f : RevocationOrReincarcerationFacts) :
    art59RevocationOrReincarceration.expected f = .established ↔
      (f.hasRevocationOrReincarcerationCircumstance = .established ∧
        f.handlesAccordingToLaw = .established) := by
  unfold art59RevocationOrReincarceration
  simp only [FactStatus.and_eq_established_iff]

theorem art59_revocation_or_reincarceration_negated_iff
    (f : RevocationOrReincarcerationFacts) :
    art59RevocationOrReincarceration.expected f = .negated ↔
      (f.hasRevocationOrReincarcerationCircumstance = .negated ∨
        f.handlesAccordingToLaw = .negated) := by
  unfold art59RevocationOrReincarceration
  simp only [FactStatus.and_eq_negated_iff]

theorem art59_revocation_or_reincarceration_edges :
    art59RevocationOrReincarceration.expected ⟨.established, .established⟩ = .established ∧
    art59RevocationOrReincarceration.expected ⟨.negated, .established⟩ = .negated ∧
    art59RevocationOrReincarceration.expected ⟨.established, .negated⟩ = .negated ∧
    art59RevocationOrReincarceration.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art59PublicSecurityPenalty.reading.source.provision.article.base,
        art59PublicSecurityPenalty.reading.source.provision.paragraph),
      (art59RevocationOrReincarceration.reading.source.provision.article.base,
        art59RevocationOrReincarceration.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(59, "1"), (59, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.ViolationSanctions
