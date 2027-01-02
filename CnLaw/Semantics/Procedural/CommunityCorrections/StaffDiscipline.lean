import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第十四条：社区矫正机构工作人员纪律要求

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第十四条：

社区矫正机构工作人员应当严格遵守宪法和法律，忠于职守，严守纪律，清正廉洁。

本模块核验第14条：严格遵守宪法和法律 ∧ 忠于职守 ∧ 严守纪律 ∧ 清正廉洁 → 第14条工作人员纪律要求成立。
“宪法和法律”“忠于职守”“严守纪律”“清正廉洁”的认定，不在本模型。

本模块不认定立法缺陷。“忠于职守”“严守纪律”“清正廉洁”及“宪法和法律”具体内容的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.StaffDiscipline

open CnLaw CnLaw.Organization

@[legal_model] structure StaffDisciplineFacts where
  /-- 严格遵守宪法和法律。 -/
  strictlyAbidesByConstitutionAndLaw : FactStatus
  /-- 忠于职守。 -/
  faithfulToDuties : FactStatus
  /-- 严守纪律。 -/
  strictlyObservesDiscipline : FactStatus
  /-- 清正廉洁。 -/
  honestAndClean : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14StaffDiscipline :
    LegalModel (StaffDisciplineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 14 "1"
       "社区矫正机构工作人员应当严格遵守宪法和法律，忠于职守，严守纪律，清正廉洁。"
     methods := [.literal]
     conclusion := "严格遵守宪法和法律 ∧ 忠于职守 ∧ 严守纪律 ∧ 清正廉洁的，第14条工作人员纪律要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第14条工作人员四项纪律要求：“忠于职守”“严守纪律”“清正廉洁”及“宪法和法律”具体内容的认定由外部事实或有权解释核定。"
     externalFacts := ["是否严格遵守宪法和法律，是否忠于职守，是否严守纪律，是否清正廉洁。"] },
   fun f =>
     ((f.strictlyAbidesByConstitutionAndLaw.and f.faithfulToDuties).and
        f.strictlyObservesDiscipline).and f.honestAndClean⟩

theorem art14_staff_discipline_iff (f : StaffDisciplineFacts) :
    art14StaffDiscipline.expected f = .established ↔
      (f.strictlyAbidesByConstitutionAndLaw = .established ∧
        f.faithfulToDuties = .established ∧
        f.strictlyObservesDiscipline = .established ∧
        f.honestAndClean = .established) := by
  unfold art14StaffDiscipline
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art14_staff_discipline_negated_iff (f : StaffDisciplineFacts) :
    art14StaffDiscipline.expected f = .negated ↔
      (f.strictlyAbidesByConstitutionAndLaw = .negated ∨
        f.faithfulToDuties = .negated ∨
        f.strictlyObservesDiscipline = .negated ∨
        f.honestAndClean = .negated) := by
  unfold art14StaffDiscipline
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art14_staff_discipline_edges :
    art14StaffDiscipline.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art14StaffDiscipline.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art14StaffDiscipline.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art14StaffDiscipline.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art14StaffDiscipline.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art14StaffDiscipline.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art14StaffDiscipline.reading.source.provision.article.base,
        art14StaffDiscipline.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(14, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.StaffDiscipline
