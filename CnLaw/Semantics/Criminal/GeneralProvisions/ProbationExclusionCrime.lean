import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第七十四条：累犯和犯罪集团的首要分子不适用缓刑

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第七十四条：

对于累犯和犯罪集团的首要分子，不适用缓刑。

本模块核验第74条的缓刑排除要件：属“累犯 ∨ 犯罪集团的首要分子”之一的，不适用缓刑；二者均不成立的，排除不成立。
第72条缓刑适用条件、第73条考验期限、第65条与第66条累犯规定、第26条犯罪集团规定不在本模型。

本模块不认定立法缺陷。“累犯”“犯罪集团”“首要分子”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalProbationExclusion

open CnLaw CnLaw.Organization

/-! ## 第74条：缓刑的排除要件 -/

@[legal_model] structure ProbationExclusionFacts where
  /-- 累犯。 -/
  isRecidivist : FactStatus
  /-- 犯罪集团的首要分子。 -/
  isPrincipalOfCriminalGroup : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74ProbationExclusion :
    LegalModel (ProbationExclusionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 74 "1"
       "对于累犯和犯罪集团的首要分子，不适用缓刑。"
     methods := [.literal]
     conclusion := "属累犯 ∨ 犯罪集团的首要分子之一的，第74条不适用缓刑；二者均不成立的不成立。"
     scopeNote := "只核第74条的缓刑排除要件：“累犯”“犯罪集团的首要分子”的认定由外部事实或有权解释核定；第72条缓刑适用条件与第73条考验期限不在本模型。"
     externalFacts := ["是否为累犯，是否为犯罪集团的首要分子。"] },
   fun f => f.isRecidivist.or f.isPrincipalOfCriminalGroup⟩

theorem art74_probation_exclusion_iff (f : ProbationExclusionFacts) :
    art74ProbationExclusion.expected f = .established ↔
      (f.isRecidivist = .established ∨ f.isPrincipalOfCriminalGroup = .established) := by
  unfold art74ProbationExclusion
  simp only [FactStatus.or_eq_established_iff]

theorem art74_probation_exclusion_negated_iff (f : ProbationExclusionFacts) :
    art74ProbationExclusion.expected f = .negated ↔
      (f.isRecidivist = .negated ∧ f.isPrincipalOfCriminalGroup = .negated) := by
  unfold art74ProbationExclusion
  simp only [FactStatus.or_eq_negated_iff]

theorem art74_probation_exclusion_edges :
    art74ProbationExclusion.expected ⟨.established, .negated⟩ = .established ∧
    art74ProbationExclusion.expected ⟨.negated, .established⟩ = .established ∧
    art74ProbationExclusion.expected ⟨.negated, .negated⟩ = .negated ∧
    art74ProbationExclusion.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art74ProbationExclusion.expected ⟨.undetermined, .established⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art74ProbationExclusion.reading.source.provision.article.base,
        art74ProbationExclusion.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(74, "1")] := rfl

end CnLaw.Semantics.CriminalProbationExclusion
