import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百零七条：体育执法机制

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百零七条：

县级以上地方人民政府应当建立体育执法机制，为体育执法提供必要保障。体育执法情况应当向社会公布，接受社会监督。

本模块核验第107条：县级以上地方人民政府建立体育执法机制 ∧ 为体育执法提供必要保障 ∧ 体育执法情况向社会公布 ∧ 接受社会监督 → 第107条要求成立。
执法机制、保障与公开监督的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsLawEnforcement

open CnLaw CnLaw.Organization

@[legal_model] structure SportsLawEnforcementFacts where
  /-- 县级以上地方人民政府建立体育执法机制。 -/
  establishesSportsLawEnforcementMechanism : FactStatus
  /-- 为体育执法提供必要保障。 -/
  providesNecessarySafeguards : FactStatus
  /-- 体育执法情况向社会公布。 -/
  publishesEnforcementSituationToSociety : FactStatus
  /-- 接受社会监督。 -/
  acceptsSocialSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art107SportsLawEnforcement :
    LegalModel (SportsLawEnforcementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 107 "1"
       "县级以上地方人民政府应当建立体育执法机制，为体育执法提供必要保障。体育执法情况应当向社会公布，接受社会监督。"
     methods := [.literal]
     conclusion := "建立体育执法机制 ∧ 为体育执法提供必要保障 ∧ 执法情况向社会公布 ∧ 接受社会监督的，第107条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第107条四要件：执法机制、保障、公开与监督的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上地方人民政府建立体育执法机制，是否提供必要保障，是否向社会公布执法情况，是否接受社会监督。"] },
   fun f =>
     ((f.establishesSportsLawEnforcementMechanism.and
        f.providesNecessarySafeguards).and
        f.publishesEnforcementSituationToSociety).and
        f.acceptsSocialSupervision⟩

theorem art107_sports_law_enforcement_iff (f : SportsLawEnforcementFacts) :
    art107SportsLawEnforcement.expected f = .established ↔
      (f.establishesSportsLawEnforcementMechanism = .established ∧
        f.providesNecessarySafeguards = .established ∧
        f.publishesEnforcementSituationToSociety = .established ∧
        f.acceptsSocialSupervision = .established) := by
  unfold art107SportsLawEnforcement
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art107_sports_law_enforcement_negated_iff (f : SportsLawEnforcementFacts) :
    art107SportsLawEnforcement.expected f = .negated ↔
      (f.establishesSportsLawEnforcementMechanism = .negated ∨
        f.providesNecessarySafeguards = .negated ∨
        f.publishesEnforcementSituationToSociety = .negated ∨
        f.acceptsSocialSupervision = .negated) := by
  unfold art107SportsLawEnforcement
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art107_sports_law_enforcement_edges :
    art107SportsLawEnforcement.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art107SportsLawEnforcement.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art107SportsLawEnforcement.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art107SportsLawEnforcement.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art107SportsLawEnforcement.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art107SportsLawEnforcement.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art107SportsLawEnforcement.reading.source.provision.article.base,
        art107SportsLawEnforcement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(107, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsLawEnforcement
