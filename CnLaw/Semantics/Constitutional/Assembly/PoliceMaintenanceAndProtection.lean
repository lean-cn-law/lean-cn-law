import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第十八条：人民警察维持秩序与保障顺利进行

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第十八条：

对于依法举行的集会、游行、示威，主管机关应当派出人民警察维持交通秩序和社会秩序，保障集会、游行、示威的顺利进行。

本模块核验第18条：依法举行的集会、游行、示威 ∧ 主管机关派出人民警察 ∧ 维持交通秩序和社会秩序 ∧ 保障集会、游行、示威顺利进行 → 第18条要求成立。
上述概念的认定，均由外部事实或有权解释核定。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.PoliceMaintenanceAndProtection

open CnLaw CnLaw.Organization

@[legal_model] structure PoliceMaintenanceFacts where
  /-- 依法举行的集会、游行、示威。 -/
  lawfullyHeldAssemblyProcessionDemonstration : FactStatus
  /-- 主管机关派出人民警察。 -/
  competentAuthorityDispatchesPeoplePolice : FactStatus
  /-- 维持交通秩序和社会秩序。 -/
  maintainsTrafficAndSocialOrder : FactStatus
  /-- 保障集会、游行、示威的顺利进行。 -/
  safeguardsSmoothConduct : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18PoliceMaintenance :
    LegalModel (PoliceMaintenanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_015", "2009-08-27"⟩ 18 "1"
       "对于依法举行的集会、游行、示威，主管机关应当派出人民警察维持交通秩序和社会秩序，保障集会、游行、示威的顺利进行。"
     methods := [.literal]
     conclusion := "依法举行集会、游行、示威 ∧ 主管机关派出人民警察 ∧ 维持交通秩序和社会秩序 ∧ 保障顺利进行的，第18条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第18条四要件：依法举行、派出警察、维持秩序与保障进行的认定由外部事实或有权解释核定。"
     externalFacts := ["集会、游行、示威是否依法举行，主管机关是否派出人民警察，是否维持交通秩序和社会秩序，是否保障其顺利进行。"] },
   fun f =>
     ((f.lawfullyHeldAssemblyProcessionDemonstration.and
        f.competentAuthorityDispatchesPeoplePolice).and
        f.maintainsTrafficAndSocialOrder).and
        f.safeguardsSmoothConduct⟩

theorem art18_police_maintenance_iff (f : PoliceMaintenanceFacts) :
    art18PoliceMaintenance.expected f = .established ↔
      (f.lawfullyHeldAssemblyProcessionDemonstration = .established ∧
        f.competentAuthorityDispatchesPeoplePolice = .established ∧
        f.maintainsTrafficAndSocialOrder = .established ∧
        f.safeguardsSmoothConduct = .established) := by
  unfold art18PoliceMaintenance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_police_maintenance_negated_iff (f : PoliceMaintenanceFacts) :
    art18PoliceMaintenance.expected f = .negated ↔
      (f.lawfullyHeldAssemblyProcessionDemonstration = .negated ∨
        f.competentAuthorityDispatchesPeoplePolice = .negated ∨
        f.maintainsTrafficAndSocialOrder = .negated ∨
        f.safeguardsSmoothConduct = .negated) := by
  unfold art18PoliceMaintenance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_police_maintenance_edges :
    art18PoliceMaintenance.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art18PoliceMaintenance.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art18PoliceMaintenance.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art18PoliceMaintenance.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art18PoliceMaintenance.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art18PoliceMaintenance.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18PoliceMaintenance.reading.source.provision.article.base,
        art18PoliceMaintenance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(18, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.PoliceMaintenanceAndProtection
