import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第二条：社区矫正的适用对象与本法适用范围

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）：

第二条：

对被判处管制、宣告缓刑、假释和暂予监外执行的罪犯，依法实行社区矫正。

对社区矫正对象的监督管理、教育帮扶等活动，适用本法。

本模块核验第2条的两款：
第一款：被判处管制 ∨ 宣告缓刑 ∨ 假释 ∨ 暂予监外执行的罪犯 → 依法实行社区矫正；
第二款：社区矫正对象 ∧ 监督管理、教育帮扶等活动 → 适用本法。
“被判处管制、宣告缓刑、假释和暂予监外执行的罪犯”“社区矫正对象”“监督管理、教育帮扶等活动”的认定，社区矫正的具体实施，不在本模型。

本模块不认定立法缺陷。“被判处管制、宣告缓刑、假释和暂予监外执行的罪犯”“社区矫正对象”“监督管理、教育帮扶等活动”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.ScopeOfApplication

open CnLaw CnLaw.Organization

/-! ## 一、第2条第一款：四类社区矫正对象（择一） -/

@[legal_model] structure CommunityCorrectionObjectFacts where
  /-- 被判处管制。 -/
  sentencedToPublicSurveillance : FactStatus
  /-- 宣告缓刑。 -/
  sentencedToSuspension : FactStatus
  /-- 假释。 -/
  sentencedToParole : FactStatus
  /-- 暂予监外执行。 -/
  sentencedToTemporaryExecutionOutsidePrison : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2CommunityCorrectionApplicability :
    LegalModel (CommunityCorrectionObjectFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 2 "1"
       "对被判处管制、宣告缓刑、假释和暂予监外执行的罪犯，依法实行社区矫正。"
     methods := [.literal]
     conclusion := "被判处管制 ∨ 宣告缓刑 ∨ 假释 ∨ 暂予监外执行的罪犯的，第2条第一款依法实行社区矫正；四类均不成立的不适用。"
     scopeNote := "只核第2条第一款四类对象的择一：“被判处管制、宣告缓刑、假释和暂予监外执行的罪犯”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否被判处管制，是否宣告缓刑，是否假释，是否暂予监外执行。"] },
   fun f =>
     ((f.sentencedToPublicSurveillance.or f.sentencedToSuspension).or
        f.sentencedToParole).or f.sentencedToTemporaryExecutionOutsidePrison⟩

theorem art2_community_correction_applicability_iff (f : CommunityCorrectionObjectFacts) :
    art2CommunityCorrectionApplicability.expected f = .established ↔
      (f.sentencedToPublicSurveillance = .established ∨
        f.sentencedToSuspension = .established ∨
        f.sentencedToParole = .established ∨
        f.sentencedToTemporaryExecutionOutsidePrison = .established) := by
  unfold art2CommunityCorrectionApplicability
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art2_community_correction_applicability_negated_iff
    (f : CommunityCorrectionObjectFacts) :
    art2CommunityCorrectionApplicability.expected f = .negated ↔
      (f.sentencedToPublicSurveillance = .negated ∧
        f.sentencedToSuspension = .negated ∧
        f.sentencedToParole = .negated ∧
        f.sentencedToTemporaryExecutionOutsidePrison = .negated) := by
  unfold art2CommunityCorrectionApplicability
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art2_community_correction_applicability_edges :
    art2CommunityCorrectionApplicability.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art2CommunityCorrectionApplicability.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art2CommunityCorrectionApplicability.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art2CommunityCorrectionApplicability.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art2CommunityCorrectionApplicability.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art2CommunityCorrectionApplicability.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第2条第二款：本法对监督管理、教育帮扶等活动的适用范围 -/

@[legal_model] structure ScopeOfLawFacts where
  /-- 社区矫正对象。 -/
  isCommunityCorrectionSubject : FactStatus
  /-- 监督管理、教育帮扶等活动。 -/
  isSupervisionOrEducationActivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2ScopeOfLaw :
    LegalModel (ScopeOfLawFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 2 "2"
       "对社区矫正对象的监督管理、教育帮扶等活动，适用本法。"
     methods := [.literal]
     conclusion := "社区矫正对象 ∧ 监督管理、教育帮扶等活动的，第2条第二款适用本法；二要件之一不成立的不适用。"
     scopeNote := "只核第2条第二款本法适用范围的二要件：“社区矫正对象”“监督管理、教育帮扶等活动”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否社区矫正对象，是否监督管理、教育帮扶等活动。"] },
   fun f => f.isCommunityCorrectionSubject.and f.isSupervisionOrEducationActivity⟩

theorem art2_scope_of_law_iff (f : ScopeOfLawFacts) :
    art2ScopeOfLaw.expected f = .established ↔
      f.isCommunityCorrectionSubject = .established ∧
        f.isSupervisionOrEducationActivity = .established := by
  unfold art2ScopeOfLaw
  simp only [FactStatus.and_eq_established_iff]

theorem art2_scope_of_law_negated_iff (f : ScopeOfLawFacts) :
    art2ScopeOfLaw.expected f = .negated ↔
      f.isCommunityCorrectionSubject = .negated ∨
        f.isSupervisionOrEducationActivity = .negated := by
  unfold art2ScopeOfLaw
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_scope_of_law_edges :
    art2ScopeOfLaw.expected ⟨.established, .established⟩ = .established ∧
    art2ScopeOfLaw.expected ⟨.negated, .established⟩ = .negated ∧
    art2ScopeOfLaw.expected ⟨.established, .negated⟩ = .negated ∧
    art2ScopeOfLaw.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2CommunityCorrectionApplicability.reading.source.provision.article.base,
        art2CommunityCorrectionApplicability.reading.source.provision.paragraph),
      (art2ScopeOfLaw.reading.source.provision.article.base,
        art2ScopeOfLaw.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1"), (2, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.ScopeOfApplication
