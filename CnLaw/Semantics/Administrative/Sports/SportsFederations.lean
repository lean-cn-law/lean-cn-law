import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六十二条：中华全国体育总会与地方体育总会

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六十二条：

中华全国体育总会和地方各级体育总会是团结各类体育组织和体育工作者、体育爱好者的群众性体育组织，应当在发展体育事业中发挥作用。

本模块核验第62条：中华全国体育总会和地方各级体育总会是团结各类体育组织和体育工作者、体育爱好者的群众性体育组织 ∧ 在发展体育事业中发挥作用 → 第62条要求成立。
组织性质与作用发挥的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsFederations

open CnLaw CnLaw.Organization

@[legal_model] structure SportsFederationsFacts where
  /-- 中华全国体育总会和地方各级体育总会是团结各类体育组织和体育工作者、体育爱好者的群众性体育组织。 -/
  isMassSportsOrganization : FactStatus
  /-- 应当在发展体育事业中发挥作用。 -/
  playsRoleInDevelopingSportsCause : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62SportsFederations :
    LegalModel (SportsFederationsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 62 "1"
       "中华全国体育总会和地方各级体育总会是团结各类体育组织和体育工作者、体育爱好者的群众性体育组织，应当在发展体育事业中发挥作用。"
     methods := [.literal]
     conclusion := "中华全国体育总会和地方各级体育总会是群众性体育组织 ∧ 在发展体育事业中发挥作用的，第62条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第62条两要件：组织性质与作用发挥的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于团结各类体育组织和体育工作者、体育爱好者的群众性体育组织，是否在发展体育事业中发挥作用。"] },
   fun f =>
     f.isMassSportsOrganization.and f.playsRoleInDevelopingSportsCause⟩

theorem art62_sports_federations_iff (f : SportsFederationsFacts) :
    art62SportsFederations.expected f = .established ↔
      (f.isMassSportsOrganization = .established ∧
        f.playsRoleInDevelopingSportsCause = .established) := by
  unfold art62SportsFederations
  simp only [FactStatus.and_eq_established_iff]

theorem art62_sports_federations_negated_iff (f : SportsFederationsFacts) :
    art62SportsFederations.expected f = .negated ↔
      (f.isMassSportsOrganization = .negated ∨
        f.playsRoleInDevelopingSportsCause = .negated) := by
  unfold art62SportsFederations
  simp only [FactStatus.and_eq_negated_iff]

theorem art62_sports_federations_edges :
    art62SportsFederations.expected ⟨.established, .established⟩ = .established ∧
    art62SportsFederations.expected ⟨.negated, .established⟩ = .negated ∧
    art62SportsFederations.expected ⟨.established, .negated⟩ = .negated ∧
    art62SportsFederations.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art62SportsFederations.reading.source.provision.article.base,
        art62SportsFederations.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(62, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsFederations
