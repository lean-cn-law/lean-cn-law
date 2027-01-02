import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第七条：英雄烈士纪念设施与人民英雄纪念碑的法律保护

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第七条：

国家建立并保护英雄烈士纪念设施，纪念、缅怀英雄烈士。

矗立在首都北京天安门广场的人民英雄纪念碑，是近代以来中国人民和中华民族争取民族独立解放、人民自由幸福和国家繁荣富强精神的象征，是国家和人民纪念、缅怀英雄烈士的永久性纪念设施。

人民英雄纪念碑及其名称、碑题、碑文、浮雕、图形、标志等受法律保护。

本模块分款核验第7条：
- 第1款：国家建立保护纪念设施 ∧ 纪念缅怀英雄烈士 → 第1款要求成立。
- 第2款：人民英雄纪念碑是民族精神象征 ∧ 是永久性纪念设施 → 第2款要求成立。
- 第3款：人民英雄纪念碑及其名称、碑题、碑文、浮雕、图形、标志等受法律保护 → 第3款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.PeopleHeroesMonumentProtection

open CnLaw CnLaw.Organization

@[legal_model] structure MemorialFacilitiesFacts where
  /-- 国家建立并保护英雄烈士纪念设施。 -/
  stateEstablishesAndProtectsMemorialFacilities : FactStatus
  /-- 纪念、缅怀英雄烈士。 -/
  commemoratesAndRemembersHeroesAndMartyrs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7MemorialFacilities :
    LegalModel (MemorialFacilitiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 7 "1"
       "国家建立并保护英雄烈士纪念设施，纪念、缅怀英雄烈士。"
     methods := [.literal]
     conclusion := "国家建立保护纪念设施 ∧ 纪念缅怀英雄烈士的，第7条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第7条第1款两要件：建立保护纪念设施及纪念缅怀的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否建立并保护英雄烈士纪念设施", "是否纪念、缅怀英雄烈士"] },
   fun f =>
     f.stateEstablishesAndProtectsMemorialFacilities.and
       f.commemoratesAndRemembersHeroesAndMartyrs⟩

theorem art7_memorial_facilities_iff (f : MemorialFacilitiesFacts) :
    art7MemorialFacilities.expected f = .established ↔
      (f.stateEstablishesAndProtectsMemorialFacilities = .established ∧
        f.commemoratesAndRemembersHeroesAndMartyrs = .established) := by
  unfold art7MemorialFacilities
  simp only [FactStatus.and_eq_established_iff]

theorem art7_memorial_facilities_negated_iff (f : MemorialFacilitiesFacts) :
    art7MemorialFacilities.expected f = .negated ↔
      (f.stateEstablishesAndProtectsMemorialFacilities = .negated ∨
        f.commemoratesAndRemembersHeroesAndMartyrs = .negated) := by
  unfold art7MemorialFacilities
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_memorial_facilities_edges :
    art7MemorialFacilities.expected ⟨.established, .established⟩ = .established ∧
    art7MemorialFacilities.expected ⟨.negated, .established⟩ = .negated ∧
    art7MemorialFacilities.expected ⟨.established, .negated⟩ = .negated ∧
    art7MemorialFacilities.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure MonumentStatusFacts where
  /-- 人民英雄纪念碑是近代以来中国人民和中华民族争取民族独立解放、人民自由幸福和国家繁荣富强精神的象征。 -/
  monumentSymbolizesNationalStruggleForIndependenceFreedomAndProsperity : FactStatus
  /-- 人民英雄纪念碑是国家和人民纪念、缅怀英雄烈士的永久性纪念设施。 -/
  monumentIsPermanentMemorialFacility : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7MonumentStatus :
    LegalModel (MonumentStatusFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 7 "2"
       "矗立在首都北京天安门广场的人民英雄纪念碑，是近代以来中国人民和中华民族争取民族独立解放、人民自由幸福和国家繁荣富强精神的象征，是国家和人民纪念、缅怀英雄烈士的永久性纪念设施。"
     methods := [.literal]
     conclusion := "人民英雄纪念碑是民族精神象征 ∧ 是国家和人民纪念缅怀英雄烈士永久性纪念设施的，第7条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第7条第2款两要件：人民英雄纪念碑象征意义及永久性纪念设施地位的认定由外部事实或有权解释核定。"
     externalFacts := ["人民英雄纪念碑是否是近代以来中国人民和中华民族争取民族独立解放、人民自由幸福和国家繁荣富强精神的象征", "是否是国家和人民纪念、缅怀英雄烈士的永久性纪念设施"] },
   fun f =>
     f.monumentSymbolizesNationalStruggleForIndependenceFreedomAndProsperity.and
       f.monumentIsPermanentMemorialFacility⟩

theorem art7_monument_status_iff (f : MonumentStatusFacts) :
    art7MonumentStatus.expected f = .established ↔
      (f.monumentSymbolizesNationalStruggleForIndependenceFreedomAndProsperity = .established ∧
        f.monumentIsPermanentMemorialFacility = .established) := by
  unfold art7MonumentStatus
  simp only [FactStatus.and_eq_established_iff]

theorem art7_monument_status_negated_iff (f : MonumentStatusFacts) :
    art7MonumentStatus.expected f = .negated ↔
      (f.monumentSymbolizesNationalStruggleForIndependenceFreedomAndProsperity = .negated ∨
        f.monumentIsPermanentMemorialFacility = .negated) := by
  unfold art7MonumentStatus
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_monument_status_edges :
    art7MonumentStatus.expected ⟨.established, .established⟩ = .established ∧
    art7MonumentStatus.expected ⟨.negated, .established⟩ = .negated ∧
    art7MonumentStatus.expected ⟨.established, .negated⟩ = .negated ∧
    art7MonumentStatus.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure MonumentLegalProtectionFacts where
  /-- 人民英雄纪念碑及其名称、碑题、碑文、浮雕、图形、标志等受法律保护。 -/
  monumentAndItsNameInscriptionReliefGraphicsAndSignsProtectedByLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7MonumentLegalProtection :
    LegalModel (MonumentLegalProtectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 7 "3"
       "人民英雄纪念碑及其名称、碑题、碑文、浮雕、图形、标志等受法律保护。"
     methods := [.literal]
     conclusion := "人民英雄纪念碑及其名称、碑题、碑文、浮雕、图形、标志等受法律保护的，第7条第3款要求成立；否则不成立。"
     scopeNote := "只核第7条第3款：人民英雄纪念碑及其名称、碑题、碑文、浮雕、图形、标志等受法律保护的认定由外部事实或有权解释核定。"
     externalFacts := ["人民英雄纪念碑及其名称、碑题、碑文、浮雕、图形、标志等是否受法律保护"] },
   fun f => f.monumentAndItsNameInscriptionReliefGraphicsAndSignsProtectedByLaw⟩

theorem art7_monument_legal_protection_iff (f : MonumentLegalProtectionFacts) :
    art7MonumentLegalProtection.expected f = .established ↔
      f.monumentAndItsNameInscriptionReliefGraphicsAndSignsProtectedByLaw = .established := by
  unfold art7MonumentLegalProtection
  rfl

theorem art7_monument_legal_protection_negated_iff (f : MonumentLegalProtectionFacts) :
    art7MonumentLegalProtection.expected f = .negated ↔
      f.monumentAndItsNameInscriptionReliefGraphicsAndSignsProtectedByLaw = .negated := by
  unfold art7MonumentLegalProtection
  rfl

theorem art7_monument_legal_protection_edges :
    art7MonumentLegalProtection.expected ⟨.established⟩ = .established ∧
    art7MonumentLegalProtection.expected ⟨.negated⟩ = .negated ∧
    art7MonumentLegalProtection.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7MemorialFacilities.reading.source.provision.article.base,
        art7MemorialFacilities.reading.source.provision.paragraph),
     (art7MonumentStatus.reading.source.provision.article.base,
        art7MonumentStatus.reading.source.provision.paragraph),
     (art7MonumentLegalProtection.reading.source.provision.article.base,
        art7MonumentLegalProtection.reading.source.provision.paragraph)] =
      [(7, "1"), (7, "2"), (7, "3")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.PeopleHeroesMonumentProtection
