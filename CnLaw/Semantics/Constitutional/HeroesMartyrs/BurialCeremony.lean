import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第十一条：安葬英雄烈士的送迎、安葬仪式

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第十一条：

安葬英雄烈士时，县级以上人民政府、军队有关部门应当举行庄严、肃穆、文明、节俭的送迎、安葬仪式。

本模块核验第11条：县级以上人民政府、军队有关部门举行送迎安葬仪式 ∧ 仪式庄严、肃穆、文明、节俭 → 第11条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.BurialCeremony

open CnLaw CnLaw.Organization

@[legal_model] structure BurialCeremonyFacts where
  /-- 县级以上人民政府、军队有关部门举行送迎、安葬仪式。 -/
  countyAndAboveGovernmentsAndMilitaryDepartmentsHoldWelcomeAndBurialCeremony : FactStatus
  /-- 仪式庄严、肃穆、文明、节俭。 -/
  ceremonyIsSolemnSoberCivilizedAndFrugal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11BurialCeremony :
    LegalModel (BurialCeremonyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 11 "1"
       "安葬英雄烈士时，县级以上人民政府、军队有关部门应当举行庄严、肃穆、文明、节俭的送迎、安葬仪式。"
     methods := [.literal]
     conclusion := "县级以上人民政府、军队有关部门举行送迎安葬仪式 ∧ 仪式庄严肃穆文明节俭的，第11条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第11条两要件：举行送迎安葬仪式及仪式庄严肃穆文明节俭的认定由外部事实或有权解释核定。"
     externalFacts := ["县级以上人民政府、军队有关部门是否举行送迎、安葬仪式", "仪式是否庄严、肃穆、文明、节俭"] },
   fun f =>
     f.countyAndAboveGovernmentsAndMilitaryDepartmentsHoldWelcomeAndBurialCeremony.and
       f.ceremonyIsSolemnSoberCivilizedAndFrugal⟩

theorem art11_burial_ceremony_iff (f : BurialCeremonyFacts) :
    art11BurialCeremony.expected f = .established ↔
      (f.countyAndAboveGovernmentsAndMilitaryDepartmentsHoldWelcomeAndBurialCeremony = .established ∧
        f.ceremonyIsSolemnSoberCivilizedAndFrugal = .established) := by
  unfold art11BurialCeremony
  simp only [FactStatus.and_eq_established_iff]

theorem art11_burial_ceremony_negated_iff (f : BurialCeremonyFacts) :
    art11BurialCeremony.expected f = .negated ↔
      (f.countyAndAboveGovernmentsAndMilitaryDepartmentsHoldWelcomeAndBurialCeremony = .negated ∨
        f.ceremonyIsSolemnSoberCivilizedAndFrugal = .negated) := by
  unfold art11BurialCeremony
  simp only [FactStatus.and_eq_negated_iff]

theorem art11_burial_ceremony_edges :
    art11BurialCeremony.expected ⟨.established, .established⟩ = .established ∧
    art11BurialCeremony.expected ⟨.negated, .established⟩ = .negated ∧
    art11BurialCeremony.expected ⟨.established, .negated⟩ = .negated ∧
    art11BurialCeremony.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11BurialCeremony.reading.source.provision.article.base,
        art11BurialCeremony.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(11, "1")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.BurialCeremony
