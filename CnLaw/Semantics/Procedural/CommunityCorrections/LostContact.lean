import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三十条：失去联系的查找、配合协助与后续处理

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三十条：

社区矫正对象失去联系的，社区矫正机构应当立即组织查找，公安机关等有关单位和人员应当予以配合协助。查找到社区矫正对象后，应当区别情形依法作出处理。

本模块核验第30条的三组要件：
组织查找：社区矫正对象失去联系 ∧ 社区矫正机构立即组织查找 → 第30条第一句组织查找要求成立；
配合协助：社区矫正对象失去联系 ∧ 公安机关等有关单位和人员予以配合协助 → 第30条第一句配合协助要求成立；
查找后处理：查找到社区矫正对象 ∧ 区别情形依法作出处理 → 第30条第二句要求成立。
“失去联系”“立即组织查找”“公安机关等有关单位和人员”“区别情形依法作出处理”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.LostContact

open CnLaw CnLaw.Organization

/-! ## 一、第30条第一句：失去联系时组织查找 -/

@[legal_model] structure SearchFacts where
  /-- 社区矫正对象失去联系。 -/
  subjectLosesContact : FactStatus
  /-- 立即组织查找。 -/
  immediatelyOrganizesSearch : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30Search :
    LegalModel (SearchFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 30 "1"
       "社区矫正对象失去联系的，社区矫正机构应当立即组织查找"
     methods := [.literal]
     conclusion := "社区矫正对象失去联系 ∧ 立即组织查找的，第30条第一句组织查找要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第30条第一句组织查找的二要件：“失去联系”“立即”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否失去联系，是否立即组织查找。"] },
   fun f => f.subjectLosesContact.and f.immediatelyOrganizesSearch⟩

theorem art30_search_iff (f : SearchFacts) :
    art30Search.expected f = .established ↔
      (f.subjectLosesContact = .established ∧
        f.immediatelyOrganizesSearch = .established) := by
  unfold art30Search
  simp only [FactStatus.and_eq_established_iff]

theorem art30_search_negated_iff (f : SearchFacts) :
    art30Search.expected f = .negated ↔
      (f.subjectLosesContact = .negated ∨
        f.immediatelyOrganizesSearch = .negated) := by
  unfold art30Search
  simp only [FactStatus.and_eq_negated_iff]

theorem art30_search_edges :
    art30Search.expected ⟨.established, .established⟩ = .established ∧
    art30Search.expected ⟨.negated, .established⟩ = .negated ∧
    art30Search.expected ⟨.established, .negated⟩ = .negated ∧
    art30Search.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第30条第一句：公安机关等有关单位和人员配合协助 -/

@[legal_model] structure CooperationFacts where
  /-- 社区矫正对象失去联系。 -/
  subjectLosesContact : FactStatus
  /-- 公安机关等有关单位和人员予以配合协助。 -/
  relevantUnitsAndPersonsCooperate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30Cooperation :
    LegalModel (CooperationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 30 "1"
       "公安机关等有关单位和人员应当予以配合协助。"
     methods := [.literal]
     conclusion := "社区矫正对象失去联系 ∧ 公安机关等有关单位和人员予以配合协助的，第30条第一句配合协助要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第30条第一句配合协助义务的二要件：“失去联系”“公安机关等有关单位和人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否失去联系，公安机关等有关单位和人员是否予以配合协助。"] },
   fun f =>
     f.subjectLosesContact.and f.relevantUnitsAndPersonsCooperate⟩

theorem art30_cooperation_iff (f : CooperationFacts) :
    art30Cooperation.expected f = .established ↔
      (f.subjectLosesContact = .established ∧
        f.relevantUnitsAndPersonsCooperate = .established) := by
  unfold art30Cooperation
  simp only [FactStatus.and_eq_established_iff]

theorem art30_cooperation_negated_iff (f : CooperationFacts) :
    art30Cooperation.expected f = .negated ↔
      (f.subjectLosesContact = .negated ∨
        f.relevantUnitsAndPersonsCooperate = .negated) := by
  unfold art30Cooperation
  simp only [FactStatus.and_eq_negated_iff]

theorem art30_cooperation_edges :
    art30Cooperation.expected ⟨.established, .established⟩ = .established ∧
    art30Cooperation.expected ⟨.negated, .established⟩ = .negated ∧
    art30Cooperation.expected ⟨.established, .negated⟩ = .negated ∧
    art30Cooperation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第30条第二句：查找到后区别情形依法处理 -/

@[legal_model] structure HandlingAfterFindingFacts where
  /-- 查找到社区矫正对象。 -/
  findsSubject : FactStatus
  /-- 区别情形依法作出处理。 -/
  handlesAccordingToCircumstancesAndLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30HandlingAfterFinding :
    LegalModel (HandlingAfterFindingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 30 "1"
       "查找到社区矫正对象后，应当区别情形依法作出处理。"
     methods := [.literal]
     conclusion := "查找到社区矫正对象 ∧ 区别情形依法作出处理的，第30条第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第30条第二句查找后处理的二要件：“区别情形依法作出处理”的具体方式由外部事实或有权解释核定。"
     externalFacts := ["是否查找到社区矫正对象，是否区别情形依法作出处理。"] },
   fun f => f.findsSubject.and f.handlesAccordingToCircumstancesAndLaw⟩

theorem art30_handling_after_finding_iff (f : HandlingAfterFindingFacts) :
    art30HandlingAfterFinding.expected f = .established ↔
      (f.findsSubject = .established ∧
        f.handlesAccordingToCircumstancesAndLaw = .established) := by
  unfold art30HandlingAfterFinding
  simp only [FactStatus.and_eq_established_iff]

theorem art30_handling_after_finding_negated_iff (f : HandlingAfterFindingFacts) :
    art30HandlingAfterFinding.expected f = .negated ↔
      (f.findsSubject = .negated ∨
        f.handlesAccordingToCircumstancesAndLaw = .negated) := by
  unfold art30HandlingAfterFinding
  simp only [FactStatus.and_eq_negated_iff]

theorem art30_handling_after_finding_edges :
    art30HandlingAfterFinding.expected ⟨.established, .established⟩ = .established ∧
    art30HandlingAfterFinding.expected ⟨.negated, .established⟩ = .negated ∧
    art30HandlingAfterFinding.expected ⟨.established, .negated⟩ = .negated ∧
    art30HandlingAfterFinding.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art30Search.reading.source.provision.article.base,
        art30Search.reading.source.provision.paragraph),
      (art30Cooperation.reading.source.provision.article.base,
        art30Cooperation.reading.source.provision.paragraph),
      (art30HandlingAfterFinding.reading.source.provision.article.base,
        art30HandlingAfterFinding.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(30, "1"), (30, "1"), (30, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.LostContact
