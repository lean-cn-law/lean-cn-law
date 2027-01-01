import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第十四条：公民、法人和其他组织依法进行调查

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第十四条：

公民、法人和其他组织可以依法进行非物质文化遗产调查。

本模块核验第14条：公民、法人和其他组织依法进行非物质文化遗产调查 → 第14条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.SurveyBySocialActors

open CnLaw CnLaw.Organization

@[legal_model] structure SurveyBySocialActorsFacts where
  /-- 公民、法人和其他组织依法进行非物质文化遗产调查。 -/
  citizensLegalPersonsAndOtherOrganizationsConductSurveyPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14SurveyBySocialActors :
    LegalModel (SurveyBySocialActorsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 14 "1"
       "公民、法人和其他组织可以依法进行非物质文化遗产调查。"
     methods := [.literal]
     conclusion := "公民、法人和其他组织依法进行非物质文化遗产调查的，第14条要求成立；否则不成立。"
     scopeNote := "只核第14条：调查主体与依法进行的认定由外部事实或有权解释核定；“可以依法进行”为裁量性规范，由输入事实标明是否进行。"
     externalFacts := ["公民、法人和其他组织是否依法进行非物质文化遗产调查。"] },
   fun f => f.citizensLegalPersonsAndOtherOrganizationsConductSurveyPerLaw⟩

theorem art14_survey_by_social_actors_iff (f : SurveyBySocialActorsFacts) :
    art14SurveyBySocialActors.expected f = .established ↔
      f.citizensLegalPersonsAndOtherOrganizationsConductSurveyPerLaw = .established := by
  unfold art14SurveyBySocialActors
  rfl

theorem art14_survey_by_social_actors_negated_iff (f : SurveyBySocialActorsFacts) :
    art14SurveyBySocialActors.expected f = .negated ↔
      f.citizensLegalPersonsAndOtherOrganizationsConductSurveyPerLaw = .negated := by
  unfold art14SurveyBySocialActors
  rfl

theorem art14_survey_by_social_actors_edges :
    art14SurveyBySocialActors.expected ⟨.established⟩ = .established ∧
    art14SurveyBySocialActors.expected ⟨.negated⟩ = .negated ∧
    art14SurveyBySocialActors.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art14SurveyBySocialActors.reading.source.provision.article.base,
        art14SurveyBySocialActors.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(14, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.SurveyBySocialActors
