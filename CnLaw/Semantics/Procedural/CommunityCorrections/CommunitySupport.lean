import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三十八条：居民委员会、村民委员会引导志愿者和社区群众开展教育帮扶

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三十八条：

居民委员会、村民委员会可以引导志愿者和社区群众，利用社区资源，采取多种形式，对有特殊困难的社区矫正对象进行必要的教育帮扶。

本模块核验第38条：居民委员会、村民委员会 ∧ 引导志愿者和社区群众 ∧ 利用社区资源 ∧ 采取多种形式 ∧ 对有特殊困难的社区矫正对象进行必要的教育帮扶 → 第38条要求成立。
“居民委员会、村民委员会”“志愿者和社区群众”“社区资源”“多种形式”“有特殊困难的社区矫正对象”“必要的教育帮扶”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.CommunitySupport

open CnLaw CnLaw.Organization

@[legal_model] structure CommunitySupportFacts where
  /-- 居民委员会、村民委员会。 -/
  isResidentsOrVillagersCommittee : FactStatus
  /-- 引导志愿者和社区群众。 -/
  guidesVolunteersAndCommunityResidents : FactStatus
  /-- 利用社区资源。 -/
  usesCommunityResources : FactStatus
  /-- 采取多种形式。 -/
  adoptsVariousForms : FactStatus
  /-- 对有特殊困难的社区矫正对象进行必要的教育帮扶。 -/
  providesEducationAssistanceToSubjectsWithSpecialDifficulties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38CommunitySupport :
    LegalModel (CommunitySupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 38 "1"
       "居民委员会、村民委员会可以引导志愿者和社区群众，利用社区资源，采取多种形式，对有特殊困难的社区矫正对象进行必要的教育帮扶。"
     methods := [.literal]
     conclusion := "居民委员会、村民委员会 ∧ 引导志愿者和社区群众 ∧ 利用社区资源 ∧ 采取多种形式 ∧ 对有特殊困难的社区矫正对象进行必要的教育帮扶的，第38条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第38条五要件：“居民委员会、村民委员会”“志愿者和社区群众”“社区资源”“多种形式”“有特殊困难的社区矫正对象”“必要的教育帮扶”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否居民委员会、村民委员会，是否引导志愿者和社区群众，是否利用社区资源，是否采取多种形式，是否对有特殊困难的社区矫正对象进行必要的教育帮扶。"] },
   fun f =>
     ((((f.isResidentsOrVillagersCommittee.and
         f.guidesVolunteersAndCommunityResidents).and
        f.usesCommunityResources).and f.adoptsVariousForms).and
      f.providesEducationAssistanceToSubjectsWithSpecialDifficulties)⟩

theorem art38_community_support_iff (f : CommunitySupportFacts) :
    art38CommunitySupport.expected f = .established ↔
      (f.isResidentsOrVillagersCommittee = .established ∧
        f.guidesVolunteersAndCommunityResidents = .established ∧
        f.usesCommunityResources = .established ∧
        f.adoptsVariousForms = .established ∧
        f.providesEducationAssistanceToSubjectsWithSpecialDifficulties = .established) := by
  unfold art38CommunitySupport
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art38_community_support_negated_iff (f : CommunitySupportFacts) :
    art38CommunitySupport.expected f = .negated ↔
      (f.isResidentsOrVillagersCommittee = .negated ∨
        f.guidesVolunteersAndCommunityResidents = .negated ∨
        f.usesCommunityResources = .negated ∨
        f.adoptsVariousForms = .negated ∨
        f.providesEducationAssistanceToSubjectsWithSpecialDifficulties = .negated) := by
  unfold art38CommunitySupport
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art38_community_support_edges :
    art38CommunitySupport.expected
      ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art38CommunitySupport.expected
      ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art38CommunitySupport.expected
      ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art38CommunitySupport.expected
      ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art38CommunitySupport.expected
      ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art38CommunitySupport.expected
      ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art38CommunitySupport.expected
      ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art38CommunitySupport.reading.source.provision.article.base,
        art38CommunitySupport.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(38, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.CommunitySupport
