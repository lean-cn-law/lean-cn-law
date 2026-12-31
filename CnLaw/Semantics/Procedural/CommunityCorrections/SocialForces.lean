import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第十三条：鼓励、支持社会力量参与

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第十三条：

国家鼓励、支持企业事业单位、社会组织、志愿者等社会力量依法参与社区矫正工作。

本模块核验第13条：国家鼓励、支持 ∧ 企业事业单位、社会组织、志愿者等社会力量 ∧ 依法参与社区矫正工作 → 第13条鼓励支持社会力量参与要求成立。
“企业事业单位、社会组织、志愿者等社会力量”“依法参与社区矫正工作”的认定，不在本模型。

本模块不认定立法缺陷。“企业事业单位、社会组织、志愿者等社会力量”“依法参与社区矫正工作”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.SocialForces

open CnLaw CnLaw.Organization

@[legal_model] structure SocialForcesFacts where
  /-- 国家鼓励、支持。 -/
  stateEncouragesAndSupports : FactStatus
  /-- 企业事业单位、社会组织、志愿者等社会力量。 -/
  isSocialForce : FactStatus
  /-- 依法参与社区矫正工作。 -/
  participatesAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13SocialForcesParticipation :
    LegalModel (SocialForcesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 13 "1"
       "国家鼓励、支持企业事业单位、社会组织、志愿者等社会力量依法参与社区矫正工作。"
     methods := [.literal]
     conclusion := "国家鼓励、支持 ∧ 企业事业单位、社会组织、志愿者等社会力量 ∧ 依法参与社区矫正工作的，第13条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第13条“国家鼓励、支持……依法参与社区矫正工作”的三要件：“企业事业单位、社会组织、志愿者等社会力量”“依法参与社区矫正工作”的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励、支持，是否企业事业单位、社会组织、志愿者等社会力量，是否依法参与社区矫正工作。"] },
   fun f =>
     (f.stateEncouragesAndSupports.and f.isSocialForce).and
       f.participatesAccordingToLaw⟩

theorem art13_social_forces_participation_iff (f : SocialForcesFacts) :
    art13SocialForcesParticipation.expected f = .established ↔
      (f.stateEncouragesAndSupports = .established ∧
        f.isSocialForce = .established ∧
        f.participatesAccordingToLaw = .established) := by
  unfold art13SocialForcesParticipation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art13_social_forces_participation_negated_iff (f : SocialForcesFacts) :
    art13SocialForcesParticipation.expected f = .negated ↔
      (f.stateEncouragesAndSupports = .negated ∨
        f.isSocialForce = .negated ∨
        f.participatesAccordingToLaw = .negated) := by
  unfold art13SocialForcesParticipation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art13_social_forces_participation_edges :
    art13SocialForcesParticipation.expected ⟨.established, .established, .established⟩ = .established ∧
    art13SocialForcesParticipation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art13SocialForcesParticipation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art13SocialForcesParticipation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art13SocialForcesParticipation.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art13SocialForcesParticipation.reading.source.provision.article.base,
        art13SocialForcesParticipation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(13, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.SocialForces
