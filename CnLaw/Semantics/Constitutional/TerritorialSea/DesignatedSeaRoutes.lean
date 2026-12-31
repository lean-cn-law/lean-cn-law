import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第九条：指定航道与分道通航制

现行《中华人民共和国领海及毗连区法》（`cn_02_022`，1992-02-25 通过并施行）第九条：

为维护航行安全和其他特殊需要，中华人民共和国政府可以要求通过中华人民共和国领海的外国船舶使用指定的航道或者依照规定的分道通航制航行，具体办法由中华人民共和国政府或者其有关主管部门公布。

本模块核验第9条：为维护航行安全和其他特殊需要 ∧ 中国政府可以要求通过中国领海的外国船舶使用指定航道或依照规定分道通航制航行 ∧ 具体办法由中国政府或其有关主管部门公布 → 第9条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes

open CnLaw CnLaw.Organization

@[legal_model] structure DesignatedSeaRoutesFacts where
  /-- 为维护航行安全和其他特殊需要。 -/
  forNavigationalSafetyAndOtherSpecialNeeds : FactStatus
  /-- 中国政府要求通过中国领海的外国船舶使用指定航道或规定的分道通航制航行。 -/
  mayRequireDesignatedRoutesOrTrafficSeparation : FactStatus
  /-- 具体办法由中国政府或其有关主管部门公布。 -/
  specificMeasuresPublishedByGovernmentOrCompetentDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9DesignatedSeaRoutes :
    LegalModel (DesignatedSeaRoutesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_022", "1992-02-25"⟩ 9 "1"
       "为维护航行安全和其他特殊需要，中华人民共和国政府可以要求通过中华人民共和国领海的外国船舶使用指定的航道或者依照规定的分道通航制航行，具体办法由中华人民共和国政府或者其有关主管部门公布。"
     methods := [.literal]
     conclusion := "为航行安全和其他特殊需要 ∧ 要求外国船舶使用指定航道或分道通航制 ∧ 具体办法由政府或主管部门公布的，第9条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第9条三要件：航行安全需要、指定航道或分道通航制要求与公布主体的认定由外部事实或有权解释核定；“可以”作为裁量要求入参。"
     externalFacts := ["是否为维护航行安全和其他特殊需要，是否中国政府要求通过中国领海的外国船舶使用指定航道或依照规定分道通航制航行，是否具体办法由中国政府或其有关主管部门公布。"] },
   fun f =>
     (f.forNavigationalSafetyAndOtherSpecialNeeds.and
        f.mayRequireDesignatedRoutesOrTrafficSeparation).and
        f.specificMeasuresPublishedByGovernmentOrCompetentDepartment⟩

theorem art9_designated_sea_routes_iff (f : DesignatedSeaRoutesFacts) :
    art9DesignatedSeaRoutes.expected f = .established ↔
      (f.forNavigationalSafetyAndOtherSpecialNeeds = .established ∧
        f.mayRequireDesignatedRoutesOrTrafficSeparation = .established ∧
        f.specificMeasuresPublishedByGovernmentOrCompetentDepartment = .established) := by
  unfold art9DesignatedSeaRoutes
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art9_designated_sea_routes_negated_iff (f : DesignatedSeaRoutesFacts) :
    art9DesignatedSeaRoutes.expected f = .negated ↔
      (f.forNavigationalSafetyAndOtherSpecialNeeds = .negated ∨
        f.mayRequireDesignatedRoutesOrTrafficSeparation = .negated ∨
        f.specificMeasuresPublishedByGovernmentOrCompetentDepartment = .negated) := by
  unfold art9DesignatedSeaRoutes
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art9_designated_sea_routes_edges :
    art9DesignatedSeaRoutes.expected ⟨.established, .established, .established⟩ = .established ∧
    art9DesignatedSeaRoutes.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art9DesignatedSeaRoutes.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art9DesignatedSeaRoutes.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art9DesignatedSeaRoutes.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art9DesignatedSeaRoutes.reading.source.provision.article.base,
        art9DesignatedSeaRoutes.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(9, "1")] := rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes
