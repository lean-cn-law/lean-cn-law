import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第二条：体育工作原则

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第二条：

体育工作坚持中国共产党的领导，坚持以人民为中心，以全民健身为基础，普及与提高相结合，推动体育事业均衡、充分发展，推进体育强国和健康中国建设。

本模块核验第2条：坚持中国共产党的领导 ∧ 坚持以人民为中心 ∧ 以全民健身为基础 ∧ 普及与提高相结合 ∧ 推动体育事业均衡、充分发展 ∧ 推进体育强国和健康中国建设 → 第2条要求成立。
上述原则的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.Principles

open CnLaw CnLaw.Organization

@[legal_model] structure WorkPrinciplesFacts where
  /-- 体育工作坚持中国共产党的领导。 -/
  upholdsCpcLeadership : FactStatus
  /-- 坚持以人民为中心。 -/
  peopleCentered : FactStatus
  /-- 以全民健身为基础。 -/
  basedOnNationalFitness : FactStatus
  /-- 普及与提高相结合。 -/
  combinesPopularizationAndImprovement : FactStatus
  /-- 推动体育事业均衡、充分发展。 -/
  promotesBalancedAdequateDevelopment : FactStatus
  /-- 推进体育强国和健康中国建设。 -/
  advancesSportsPowerAndHealthyChina : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2WorkPrinciples :
    LegalModel (WorkPrinciplesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 2 "1"
       "体育工作坚持中国共产党的领导，坚持以人民为中心，以全民健身为基础，普及与提高相结合，推动体育事业均衡、充分发展，推进体育强国和健康中国建设。"
     methods := [.literal]
     conclusion := "坚持中国共产党的领导 ∧ 坚持以人民为中心 ∧ 以全民健身为基础 ∧ 普及与提高相结合 ∧ 推动体育事业均衡、充分发展 ∧ 推进体育强国和健康中国建设的，第2条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第2条六项原则：各项原则的认定由外部事实或有权解释核定。"
     externalFacts := ["是否坚持中国共产党的领导，是否坚持以人民为中心，是否以全民健身为基础，是否普及与提高相结合，是否推动体育事业均衡、充分发展，是否推进体育强国和健康中国建设。"] },
   fun f =>
     ((((f.upholdsCpcLeadership.and f.peopleCentered).and
        f.basedOnNationalFitness).and f.combinesPopularizationAndImprovement).and
        f.promotesBalancedAdequateDevelopment).and f.advancesSportsPowerAndHealthyChina⟩

theorem art2_work_principles_iff (f : WorkPrinciplesFacts) :
    art2WorkPrinciples.expected f = .established ↔
      (f.upholdsCpcLeadership = .established ∧
        f.peopleCentered = .established ∧
        f.basedOnNationalFitness = .established ∧
        f.combinesPopularizationAndImprovement = .established ∧
        f.promotesBalancedAdequateDevelopment = .established ∧
        f.advancesSportsPowerAndHealthyChina = .established) := by
  unfold art2WorkPrinciples
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_work_principles_negated_iff (f : WorkPrinciplesFacts) :
    art2WorkPrinciples.expected f = .negated ↔
      (f.upholdsCpcLeadership = .negated ∨
        f.peopleCentered = .negated ∨
        f.basedOnNationalFitness = .negated ∨
        f.combinesPopularizationAndImprovement = .negated ∨
        f.promotesBalancedAdequateDevelopment = .negated ∨
        f.advancesSportsPowerAndHealthyChina = .negated) := by
  unfold art2WorkPrinciples
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_work_principles_edges :
    art2WorkPrinciples.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art2WorkPrinciples.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art2WorkPrinciples.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art2WorkPrinciples.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art2WorkPrinciples.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art2WorkPrinciples.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art2WorkPrinciples.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art2WorkPrinciples.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2WorkPrinciples.reading.source.provision.article.base,
        art2WorkPrinciples.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.Principles
