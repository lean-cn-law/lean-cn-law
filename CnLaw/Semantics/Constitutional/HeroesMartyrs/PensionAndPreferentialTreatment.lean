import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第二十一条：英雄烈士抚恤优待制度与定期走访慰问

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第二十一条：

国家实行英雄烈士抚恤优待制度。英雄烈士遗属按照国家规定享受教育、就业、养老、住房、医疗等方面的优待。抚恤优待水平应当与国民经济和社会发展相适应并逐步提高。

国务院有关部门、军队有关部门和地方人民政府应当关心英雄烈士遗属的生活情况，每年定期走访慰问英雄烈士遗属。

本模块分款核验第21条：
- 第1款：实行抚恤优待制度 ∧ 遗属按国家规定享受教育就业养老住房医疗等优待 ∧ 抚恤优待水平与国民经济和社会发展相适应逐步提高 → 第1款要求成立。
- 第2款：关心遗属生活情况 ∧ 每年定期走访慰问 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.PensionAndPreferentialTreatment

open CnLaw CnLaw.Organization

@[legal_model] structure PensionAndPreferenceFacts where
  /-- 国家实行英雄烈士抚恤优待制度。 -/
  stateImplementsPensionAndPreferentialTreatmentSystem : FactStatus
  /-- 英雄烈士遗属按照国家规定享受教育、就业、养老、住房、医疗等方面的优待。 -/
  survivorsEnjoyPreferentialTreatmentInEducationEmploymentElderlyCareHousingAndMedicalCarePerStateRegulations : FactStatus
  /-- 抚恤优待水平与国民经济和社会发展相适应并逐步提高。 -/
  pensionAndPreferenceLevelAdaptsToEconomyAndSocietyAndGraduallyImproves : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21PensionAndPreference :
    LegalModel (PensionAndPreferenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 21 "1"
       "国家实行英雄烈士抚恤优待制度。英雄烈士遗属按照国家规定享受教育、就业、养老、住房、医疗等方面的优待。抚恤优待水平应当与国民经济和社会发展相适应并逐步提高。"
     methods := [.literal]
     conclusion := "实行抚恤优待制度 ∧ 遗属按国家规定享受教育就业养老住房医疗等优待 ∧ 抚恤优待水平与国民经济和社会发展相适应逐步提高的，第21条第1款要求成立；三项之一不成立的不成立。"
     scopeNote := "只核第21条第1款三项：抚恤优待制度、遗属各类优待及水平适应逐步提高的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否实行英雄烈士抚恤优待制度", "英雄烈士遗属是否按照国家规定享受教育、就业、养老、住房、医疗等方面的优待", "抚恤优待水平是否与国民经济和社会发展相适应并逐步提高"] },
   fun f =>
     (f.stateImplementsPensionAndPreferentialTreatmentSystem.and
        f.survivorsEnjoyPreferentialTreatmentInEducationEmploymentElderlyCareHousingAndMedicalCarePerStateRegulations).and
        f.pensionAndPreferenceLevelAdaptsToEconomyAndSocietyAndGraduallyImproves⟩

theorem art21_pension_and_preference_iff (f : PensionAndPreferenceFacts) :
    art21PensionAndPreference.expected f = .established ↔
      (f.stateImplementsPensionAndPreferentialTreatmentSystem = .established ∧
        f.survivorsEnjoyPreferentialTreatmentInEducationEmploymentElderlyCareHousingAndMedicalCarePerStateRegulations = .established ∧
        f.pensionAndPreferenceLevelAdaptsToEconomyAndSocietyAndGraduallyImproves = .established) := by
  unfold art21PensionAndPreference
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_pension_and_preference_negated_iff (f : PensionAndPreferenceFacts) :
    art21PensionAndPreference.expected f = .negated ↔
      (f.stateImplementsPensionAndPreferentialTreatmentSystem = .negated ∨
        f.survivorsEnjoyPreferentialTreatmentInEducationEmploymentElderlyCareHousingAndMedicalCarePerStateRegulations = .negated ∨
        f.pensionAndPreferenceLevelAdaptsToEconomyAndSocietyAndGraduallyImproves = .negated) := by
  unfold art21PensionAndPreference
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_pension_and_preference_edges :
    art21PensionAndPreference.expected ⟨.established, .established, .established⟩ = .established ∧
    art21PensionAndPreference.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art21PensionAndPreference.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art21PensionAndPreference.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art21PensionAndPreference.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CareAndVisitsFacts where
  /-- 国务院有关部门、军队有关部门和地方人民政府关心英雄烈士遗属的生活情况。 -/
  caresAboutLivingConditionsOfSurvivors : FactStatus
  /-- 每年定期走访慰问英雄烈士遗属。 -/
  visitsAndComfortsSurvivorsRegularlyEveryYear : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21CareAndVisits :
    LegalModel (CareAndVisitsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 21 "2"
       "国务院有关部门、军队有关部门和地方人民政府应当关心英雄烈士遗属的生活情况，每年定期走访慰问英雄烈士遗属。"
     methods := [.literal]
     conclusion := "关心遗属生活情况 ∧ 每年定期走访慰问的，第21条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第21条第2款两要件：关心遗属生活及每年定期走访慰问的认定由外部事实或有权解释核定。"
     externalFacts := ["国务院有关部门、军队有关部门和地方人民政府是否关心英雄烈士遗属的生活情况", "是否每年定期走访慰问英雄烈士遗属"] },
   fun f =>
     f.caresAboutLivingConditionsOfSurvivors.and
       f.visitsAndComfortsSurvivorsRegularlyEveryYear⟩

theorem art21_care_and_visits_iff (f : CareAndVisitsFacts) :
    art21CareAndVisits.expected f = .established ↔
      (f.caresAboutLivingConditionsOfSurvivors = .established ∧
        f.visitsAndComfortsSurvivorsRegularlyEveryYear = .established) := by
  unfold art21CareAndVisits
  simp only [FactStatus.and_eq_established_iff]

theorem art21_care_and_visits_negated_iff (f : CareAndVisitsFacts) :
    art21CareAndVisits.expected f = .negated ↔
      (f.caresAboutLivingConditionsOfSurvivors = .negated ∨
        f.visitsAndComfortsSurvivorsRegularlyEveryYear = .negated) := by
  unfold art21CareAndVisits
  simp only [FactStatus.and_eq_negated_iff]

theorem art21_care_and_visits_edges :
    art21CareAndVisits.expected ⟨.established, .established⟩ = .established ∧
    art21CareAndVisits.expected ⟨.negated, .established⟩ = .negated ∧
    art21CareAndVisits.expected ⟨.established, .negated⟩ = .negated ∧
    art21CareAndVisits.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art21PensionAndPreference.reading.source.provision.article.base,
        art21PensionAndPreference.reading.source.provision.paragraph),
     (art21CareAndVisits.reading.source.provision.article.base,
        art21CareAndVisits.reading.source.provision.paragraph)] =
      [(21, "1"), (21, "2")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.PensionAndPreferentialTreatment
