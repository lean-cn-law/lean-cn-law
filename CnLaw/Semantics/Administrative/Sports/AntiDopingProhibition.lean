import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五十三条：体育运动中的反兴奋剂禁止

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五十三条：

国家提倡健康文明、公平竞争的体育运动，禁止在体育运动中使用兴奋剂。

任何组织和个人不得组织、强迫、欺骗、教唆、引诱体育运动参加者在体育运动中使用兴奋剂，不得向体育运动参加者提供或者变相提供兴奋剂。

本模块核验第53条：提倡健康文明、公平竞争的体育运动 ∧ 禁止在体育运动中使用兴奋剂 ∧ 不得组织、强迫、欺骗、教唆、引诱体育运动参加者使用兴奋剂 ∧ 不得向体育运动参加者提供或者变相提供兴奋剂 → 第53条要求成立。
各项禁止行为的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 53, "1"⟩
  quotation := "国家提倡健康文明、公平竞争的体育运动，禁止在体育运动中使用兴奋剂。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 53, "2"⟩
  quotation := "任何组织和个人不得组织、强迫、欺骗、教唆、引诱体育运动参加者在体育运动中使用兴奋剂，不得向体育运动参加者提供或者变相提供兴奋剂。"

@[legal_model] structure AntiDopingProhibitionFacts where
  /-- 国家提倡健康文明、公平竞争的体育运动。 -/
  advocatesHealthyCivilizedFairSports : FactStatus
  /-- 不存在在体育运动中使用兴奋剂。 -/
  noUseOfDopingInSports : FactStatus
  /-- 不存在组织、强迫、欺骗、教唆、引诱体育运动参加者使用兴奋剂。 -/
  noOrganizationCoercionDeceptionInstigationOrInducement : FactStatus
  /-- 不存在向体育运动参加者提供或者变相提供兴奋剂。 -/
  noProvisionOrDisguisedProvisionOfDoping : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art53AntiDopingProhibition :
    LegalModel (AntiDopingProhibitionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定任何组织和个人不得组织、强迫、欺骗、教唆、引诱使用兴奋剂，不得提供或者变相提供兴奋剂。"⟩]
     conclusion := "提倡健康文明、公平竞争的体育运动 ∧ 未使用兴奋剂 ∧ 未组织强迫欺骗教唆引诱使用兴奋剂 ∧ 未提供或变相提供兴奋剂的，第53条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第53条四要件：禁止行为以“未发生”的事实入参；兴奋剂、引诱等具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否提倡健康文明、公平竞争的体育运动，是否未在体育运动中使用兴奋剂，是否未组织、强迫、欺骗、教唆、引诱使用兴奋剂，是否未提供或变相提供兴奋剂。"] },
   fun f =>
     ((f.advocatesHealthyCivilizedFairSports.and
        f.noUseOfDopingInSports).and
        f.noOrganizationCoercionDeceptionInstigationOrInducement).and
        f.noProvisionOrDisguisedProvisionOfDoping⟩

theorem art53_anti_doping_prohibition_iff (f : AntiDopingProhibitionFacts) :
    art53AntiDopingProhibition.expected f = .established ↔
      (f.advocatesHealthyCivilizedFairSports = .established ∧
        f.noUseOfDopingInSports = .established ∧
        f.noOrganizationCoercionDeceptionInstigationOrInducement = .established ∧
        f.noProvisionOrDisguisedProvisionOfDoping = .established) := by
  unfold art53AntiDopingProhibition
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art53_anti_doping_prohibition_negated_iff (f : AntiDopingProhibitionFacts) :
    art53AntiDopingProhibition.expected f = .negated ↔
      (f.advocatesHealthyCivilizedFairSports = .negated ∨
        f.noUseOfDopingInSports = .negated ∨
        f.noOrganizationCoercionDeceptionInstigationOrInducement = .negated ∨
        f.noProvisionOrDisguisedProvisionOfDoping = .negated) := by
  unfold art53AntiDopingProhibition
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art53_anti_doping_prohibition_edges :
    art53AntiDopingProhibition.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art53AntiDopingProhibition.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art53AntiDopingProhibition.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art53AntiDopingProhibition.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art53AntiDopingProhibition.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art53AntiDopingProhibition.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art53_supporting_provision :
    paragraph2Text.provision.article.base = 53 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art53AntiDopingProhibition.reading.source.provision.article.base,
        art53AntiDopingProhibition.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(53, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition
