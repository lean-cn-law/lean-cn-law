import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第四十二条：组织参加公益活动

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第四十二条：

社区矫正机构可以根据社区矫正对象的个人特长，组织其参加公益活动，修复社会关系，培养社会责任感。

本模块核验第42条：根据社区矫正对象的个人特长 ∧ 组织其参加公益活动 ∧ 修复社会关系 ∧ 培养社会责任感 → 第42条要求成立。
“个人特长”“公益活动”“修复社会关系”“培养社会责任感”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.PublicWelfare

open CnLaw CnLaw.Organization

@[legal_model] structure PublicWelfareFacts where
  /-- 根据社区矫正对象的个人特长。 -/
  basedOnPersonalStrengths : FactStatus
  /-- 组织其参加公益活动。 -/
  organizesParticipationInPublicWelfareActivities : FactStatus
  /-- 修复社会关系。 -/
  repairsSocialRelations : FactStatus
  /-- 培养社会责任感。 -/
  cultivatesSocialResponsibility : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42PublicWelfare :
    LegalModel (PublicWelfareFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 42 "1"
       "社区矫正机构可以根据社区矫正对象的个人特长，组织其参加公益活动，修复社会关系，培养社会责任感。"
     methods := [.literal]
     conclusion := "根据社区矫正对象的个人特长 ∧ 组织其参加公益活动 ∧ 修复社会关系 ∧ 培养社会责任感的，第42条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第42条“根据个人特长，组织参加公益活动，修复社会关系，培养社会责任感”的四要件：“个人特长”“公益活动”“修复社会关系”“培养社会责任感”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据社区矫正对象的个人特长，是否组织其参加公益活动，是否修复社会关系，是否培养社会责任感。"] },
   fun f =>
     ((f.basedOnPersonalStrengths.and
        f.organizesParticipationInPublicWelfareActivities).and
       f.repairsSocialRelations).and f.cultivatesSocialResponsibility⟩

theorem art42_public_welfare_iff (f : PublicWelfareFacts) :
    art42PublicWelfare.expected f = .established ↔
      (f.basedOnPersonalStrengths = .established ∧
        f.organizesParticipationInPublicWelfareActivities = .established ∧
        f.repairsSocialRelations = .established ∧
        f.cultivatesSocialResponsibility = .established) := by
  unfold art42PublicWelfare
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art42_public_welfare_negated_iff (f : PublicWelfareFacts) :
    art42PublicWelfare.expected f = .negated ↔
      (f.basedOnPersonalStrengths = .negated ∨
        f.organizesParticipationInPublicWelfareActivities = .negated ∨
        f.repairsSocialRelations = .negated ∨
        f.cultivatesSocialResponsibility = .negated) := by
  unfold art42PublicWelfare
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art42_public_welfare_edges :
    art42PublicWelfare.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art42PublicWelfare.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art42PublicWelfare.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art42PublicWelfare.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art42PublicWelfare.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art42PublicWelfare.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art42PublicWelfare.reading.source.provision.article.base,
        art42PublicWelfare.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(42, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.PublicWelfare
