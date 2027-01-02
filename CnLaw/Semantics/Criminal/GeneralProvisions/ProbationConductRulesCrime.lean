import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第七十五条：缓刑应遵守的规定

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第七十五条：

被宣告缓刑的犯罪分子，应当遵守下列规定：

（一）遵守法律、行政法规，服从监督；

（二）按照考察机关的规定报告自己的活动情况；

（三）遵守考察机关关于会客的规定；

（四）离开所居住的市、县或者迁居，应当报经考察机关批准。

本模块核验第75条缓刑应遵守的四项规定：被宣告缓刑的犯罪分子须同时遵守第（一）至（四）项规定。
四项规定各自的具体认定、违反规定的后果（第77条第二款撤销缓刑）不在本模型。

本模块不认定立法缺陷。“遵守法律、行政法规，服从监督”“按照考察机关的规定报告自己的活动情况”“关于会客的规定”
“离开所居住的市、县或者迁居，应当报经考察机关批准”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalProbationConductRules

open CnLaw CnLaw.Organization

/-! ## 第75条：缓刑应遵守的四项规定 -/

@[legal_model] structure ProbationConductRulesFacts where
  /-- （一）遵守法律、行政法规，服从监督。 -/
  observesLawsAndAcceptsSupervision : FactStatus
  /-- （二）按照考察机关的规定报告自己的活动情况。 -/
  reportsActivitiesAsRequired : FactStatus
  /-- （三）遵守考察机关关于会客的规定。 -/
  observesVisitingRules : FactStatus
  /-- （四）离开所居住的市、县或者迁居，报经考察机关批准。 -/
  obtainsApprovalForLeavingOrMoving : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art75ConductRules :
    LegalModel (ProbationConductRulesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 75 "1"
       "被宣告缓刑的犯罪分子，应当遵守下列规定：（一）遵守法律、行政法规，服从监督；（二）按照考察机关的规定报告自己的活动情况；（三）遵守考察机关关于会客的规定；（四）离开所居住的市、县或者迁居，应当报经考察机关批准。"
     methods := [.literal]
     conclusion := "被宣告缓刑的犯罪分子同时遵守第75条第（一）至（四）项规定的，第75条要求获得满足；任一规定未遵守的不满足。"
     scopeNote := "只核第75条四项规定的合取：“遵守法律、行政法规，服从监督”“报告自己的活动情况”“关于会客的规定”“离开所居住的市、县或者迁居，报经考察机关批准”的认定由外部事实或有权解释核定；违反规定的后果（第77条）不在本模型。"
     externalFacts := ["是否遵守法律、行政法规并服从监督，是否按照考察机关的规定报告自己的活动情况，是否遵守考察机关关于会客的规定，离开所居住的市、县或者迁居是否报经考察机关批准。"] },
   fun f =>
     (((f.observesLawsAndAcceptsSupervision.and f.reportsActivitiesAsRequired).and
       f.observesVisitingRules).and f.obtainsApprovalForLeavingOrMoving)⟩

theorem art75_conduct_rules_iff (f : ProbationConductRulesFacts) :
    art75ConductRules.expected f = .established ↔
      (f.observesLawsAndAcceptsSupervision = .established ∧
        f.reportsActivitiesAsRequired = .established ∧
        f.observesVisitingRules = .established ∧
        f.obtainsApprovalForLeavingOrMoving = .established) := by
  unfold art75ConductRules
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art75_conduct_rules_negated_iff (f : ProbationConductRulesFacts) :
    art75ConductRules.expected f = .negated ↔
      (f.observesLawsAndAcceptsSupervision = .negated ∨
        f.reportsActivitiesAsRequired = .negated ∨
        f.observesVisitingRules = .negated ∨
        f.obtainsApprovalForLeavingOrMoving = .negated) := by
  unfold art75ConductRules
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art75_conduct_rules_edges :
    art75ConductRules.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art75ConductRules.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art75ConductRules.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art75ConductRules.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art75ConductRules.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art75ConductRules.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art75ConductRules.expected ⟨.established, .established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art75ConductRules.reading.source.provision.article.base,
        art75ConductRules.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(75, "1")] := rfl

end CnLaw.Semantics.CriminalProbationConductRules
