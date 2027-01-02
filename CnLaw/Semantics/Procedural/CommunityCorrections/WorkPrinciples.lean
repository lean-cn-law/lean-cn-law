import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三条：社区矫正工作原则与目标

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三条：

社区矫正工作坚持监督管理与教育帮扶相结合，专门机关与社会力量相结合，采取分类管理、个别化矫正，有针对性地消除社区矫正对象可能重新犯罪的因素，帮助其成为守法公民。

本模块核验第3条工作原则与目标的五项：
监督管理与教育帮扶相结合 ∧ 专门机关与社会力量相结合 ∧ 采取分类管理、个别化矫正 ∧ 有针对性地消除社区矫正对象可能重新犯罪的因素 ∧ 帮助其成为守法公民 → 第3条工作原则与目标要求成立。
“监督管理与教育帮扶”“专门机关与社会力量”“分类管理、个别化矫正”“可能重新犯罪的因素”“守法公民”的认定与具体实施，不在本模型。

本模块不认定立法缺陷。“监督管理与教育帮扶”“专门机关与社会力量”“分类管理、个别化矫正”“可能重新犯罪的因素”“守法公民”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.WorkPrinciples

open CnLaw CnLaw.Organization

/-! ## 第3条：工作原则与目标的五项 -/

@[legal_model] structure WorkPrinciplesFacts where
  /-- 监督管理与教育帮扶相结合。 -/
  combinesSupervisionWithEducation : FactStatus
  /-- 专门机关与社会力量相结合。 -/
  combinesSpecializedOrgansWithSocialForces : FactStatus
  /-- 采取分类管理、个别化矫正。 -/
  adoptsClassifiedManagementAndIndividualizedCorrection : FactStatus
  /-- 有针对性地消除社区矫正对象可能重新犯罪的因素。 -/
  eliminatesRecidivismFactors : FactStatus
  /-- 帮助其成为守法公民。 -/
  helpsBecomeLawAbidingCitizen : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3WorkPrinciples :
    LegalModel (WorkPrinciplesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 3 "1"
       "社区矫正工作坚持监督管理与教育帮扶相结合，专门机关与社会力量相结合，采取分类管理、个别化矫正，有针对性地消除社区矫正对象可能重新犯罪的因素，帮助其成为守法公民。"
     methods := [.literal]
     conclusion := "监督管理与教育帮扶相结合 ∧ 专门机关与社会力量相结合 ∧ 采取分类管理、个别化矫正 ∧ 有针对性地消除社区矫正对象可能重新犯罪的因素 ∧ 帮助其成为守法公民的，第3条工作原则与目标要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第3条工作原则与目标的五项：“监督管理与教育帮扶”“专门机关与社会力量”“分类管理、个别化矫正”“可能重新犯罪的因素”“守法公民”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否监督管理与教育帮扶相结合，是否专门机关与社会力量相结合，是否采取分类管理、个别化矫正，是否有针对性地消除社区矫正对象可能重新犯罪的因素，是否帮助其成为守法公民。"] },
   fun f =>
     (((f.combinesSupervisionWithEducation.and
        f.combinesSpecializedOrgansWithSocialForces).and
       f.adoptsClassifiedManagementAndIndividualizedCorrection).and
      f.eliminatesRecidivismFactors).and
     f.helpsBecomeLawAbidingCitizen⟩

theorem art3_work_principles_iff (f : WorkPrinciplesFacts) :
    art3WorkPrinciples.expected f = .established ↔
      (f.combinesSupervisionWithEducation = .established ∧
        f.combinesSpecializedOrgansWithSocialForces = .established ∧
        f.adoptsClassifiedManagementAndIndividualizedCorrection = .established ∧
        f.eliminatesRecidivismFactors = .established ∧
        f.helpsBecomeLawAbidingCitizen = .established) := by
  unfold art3WorkPrinciples
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_work_principles_negated_iff (f : WorkPrinciplesFacts) :
    art3WorkPrinciples.expected f = .negated ↔
      (f.combinesSupervisionWithEducation = .negated ∨
        f.combinesSpecializedOrgansWithSocialForces = .negated ∨
        f.adoptsClassifiedManagementAndIndividualizedCorrection = .negated ∨
        f.eliminatesRecidivismFactors = .negated ∨
        f.helpsBecomeLawAbidingCitizen = .negated) := by
  unfold art3WorkPrinciples
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_work_principles_edges :
    art3WorkPrinciples.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art3WorkPrinciples.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art3WorkPrinciples.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art3WorkPrinciples.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art3WorkPrinciples.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art3WorkPrinciples.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art3WorkPrinciples.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined ∧
    art3WorkPrinciples.expected ⟨.established, .undetermined, .established, .established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3WorkPrinciples.reading.source.provision.article.base,
        art3WorkPrinciples.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(3, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.WorkPrinciples
