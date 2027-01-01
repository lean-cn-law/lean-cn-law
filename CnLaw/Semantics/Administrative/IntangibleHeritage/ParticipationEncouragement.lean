import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第九条：鼓励和支持社会参与

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第九条：

国家鼓励和支持公民、法人和其他组织参与非物质文化遗产保护工作。

本模块核验第9条：国家鼓励和支持公民、法人和其他组织参与非物质文化遗产保护工作 → 第9条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.ParticipationEncouragement

open CnLaw CnLaw.Organization

@[legal_model] structure ParticipationEncouragementFacts where
  /-- 国家鼓励和支持公民、法人和其他组织参与非物质文化遗产保护工作。 -/
  stateEncouragesCitizensLegalPersonsAndOrganizationsParticipation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9ParticipationEncouragement :
    LegalModel (ParticipationEncouragementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 9 "1"
       "国家鼓励和支持公民、法人和其他组织参与非物质文化遗产保护工作。"
     methods := [.literal]
     conclusion := "国家鼓励和支持公民、法人和其他组织参与非物质文化遗产保护工作的，第9条要求成立；否则不成立。"
     scopeNote := "只核第9条：国家鼓励支持举措与公民、法人和其他组织参与的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励和支持公民、法人和其他组织参与非物质文化遗产保护工作。"] },
   fun f => f.stateEncouragesCitizensLegalPersonsAndOrganizationsParticipation⟩

theorem art9_participation_encouragement_iff (f : ParticipationEncouragementFacts) :
    art9ParticipationEncouragement.expected f = .established ↔
      f.stateEncouragesCitizensLegalPersonsAndOrganizationsParticipation = .established := by
  unfold art9ParticipationEncouragement
  rfl

theorem art9_participation_encouragement_negated_iff (f : ParticipationEncouragementFacts) :
    art9ParticipationEncouragement.expected f = .negated ↔
      f.stateEncouragesCitizensLegalPersonsAndOrganizationsParticipation = .negated := by
  unfold art9ParticipationEncouragement
  rfl

theorem art9_participation_encouragement_edges :
    art9ParticipationEncouragement.expected ⟨.established⟩ = .established ∧
    art9ParticipationEncouragement.expected ⟨.negated⟩ = .negated ∧
    art9ParticipationEncouragement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art9ParticipationEncouragement.reading.source.provision.article.base,
        art9ParticipationEncouragement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(9, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.ParticipationEncouragement
