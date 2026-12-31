import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三十九条：管制期间应当遵守的规定

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第三十九条：

被判处管制的犯罪分子，在执行期间，应当遵守下列规定：

（一）遵守法律、行政法规，服从监督；

（二）未经执行机关批准，不得行使言论、出版、集会、结社、游行、示威自由的权利；

（三）按照执行机关规定报告自己的活动情况；

（四）遵守执行机关关于会客的规定；

（五）离开所居住的市、县或者迁居，应当报经执行机关批准。

对于被判处管制的犯罪分子，在劳动中应当同工同酬。

本模块核验第39条第（一）至（五）项规定的合取：被判处管制者在执行期间须同时遵守上述五项义务。
“执行机关”的具体机构、同工同酬（第二款）、违反规定的后果与第38条管制期限，不在本模型。

本模块不认定立法缺陷。“遵守法律、行政法规，服从监督”“未经执行机关批准不得行使……自由权利”“报告活动情况”“关于会客的规定”
“离开所居住的市、县或者迁居报经批准”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPublicSurveillanceDuties

open CnLaw CnLaw.Organization

/-! ## 第39条：管制期间的五项义务 -/

@[legal_model] structure PublicSurveillanceDutiesFacts where
  /-- （一）遵守法律、行政法规，服从监督。 -/
  observesLawsAndAcceptsSupervision : FactStatus
  /-- （二）未经执行机关批准，不得行使言论、出版、集会、结社、游行、示威自由的权利。 -/
  abstainsFromPoliticalFreedomsWithoutApproval : FactStatus
  /-- （三）按照执行机关规定报告自己的活动情况。 -/
  reportsActivitiesAsRequired : FactStatus
  /-- （四）遵守执行机关关于会客的规定。 -/
  observesVisitingRules : FactStatus
  /-- （五）离开所居住的市、县或者迁居，报经执行机关批准。 -/
  obtainsApprovalForLeavingOrMoving : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39Duties :
    LegalModel (PublicSurveillanceDutiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 39 "1"
       "被判处管制的犯罪分子，在执行期间，应当遵守下列规定：（一）遵守法律、行政法规，服从监督；（二）未经执行机关批准，不得行使言论、出版、集会、结社、游行、示威自由的权利；（三）按照执行机关规定报告自己的活动情况；（四）遵守执行机关关于会客的规定；（五）离开所居住的市、县或者迁居，应当报经执行机关批准。"
     methods := [.literal]
     conclusion := "被判处管制的犯罪分子同时遵守第（一）至（五）项规定的，第39条要求获得满足；任一规定未遵守的不满足。"
     scopeNote := "只核第39条五项规定的合取：“遵守法律、行政法规，服从监督”“未经批准不得行使自由权利”“报告活动情况”“会客规定”“离开或者迁居报经批准”的认定由外部事实或有权解释核定；同工同酬（第二款）不在本模型。"
     externalFacts := ["是否遵守五项管制规定（逐项）。"] },
   fun f =>
     ((((f.observesLawsAndAcceptsSupervision.and
        f.abstainsFromPoliticalFreedomsWithoutApproval).and
       f.reportsActivitiesAsRequired).and f.observesVisitingRules).and
       f.obtainsApprovalForLeavingOrMoving)⟩

theorem art39_duties_iff (f : PublicSurveillanceDutiesFacts) :
    art39Duties.expected f = .established ↔
      (f.observesLawsAndAcceptsSupervision = .established ∧
        f.abstainsFromPoliticalFreedomsWithoutApproval = .established ∧
        f.reportsActivitiesAsRequired = .established ∧
        f.observesVisitingRules = .established ∧
        f.obtainsApprovalForLeavingOrMoving = .established) := by
  unfold art39Duties
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art39_duties_negated_iff (f : PublicSurveillanceDutiesFacts) :
    art39Duties.expected f = .negated ↔
      (f.observesLawsAndAcceptsSupervision = .negated ∨
        f.abstainsFromPoliticalFreedomsWithoutApproval = .negated ∨
        f.reportsActivitiesAsRequired = .negated ∨
        f.observesVisitingRules = .negated ∨
        f.obtainsApprovalForLeavingOrMoving = .negated) := by
  unfold art39Duties
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art39_duties_edges :
    art39Duties.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art39Duties.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art39Duties.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art39Duties.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art39Duties.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art39Duties.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art39Duties.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined ∧
    art39Duties.expected ⟨.established, .established, .established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art39Duties.reading.source.provision.article.base,
        art39Duties.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(39, "1")] := rfl

end CnLaw.Semantics.CriminalPublicSurveillanceDuties
