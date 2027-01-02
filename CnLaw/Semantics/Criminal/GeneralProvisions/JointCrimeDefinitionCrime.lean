import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二十五条：共同犯罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第二十五条：

第一款：共同犯罪是指二人以上共同故意犯罪。

第二款：二人以上共同过失犯罪，不以共同犯罪论处；应当负刑事责任的，按照他们所犯的罪分别处罚。

本模块按「共同犯罪成立 → 共同过失犯罪排除」核验第25条：
第一款共同犯罪为“二人以上 ∧ 共同故意犯罪”；
第二款“二人以上共同过失犯罪”不以共同犯罪论处（应当负刑事责任的，按照他们所犯的罪分别处罚）。
共同犯罪人的分类（主犯、从犯、胁从犯、教唆犯）、第26条至第29条与共同犯罪的中止、未完成形态不在本模型。

本模块不认定立法缺陷。“二人以上”“共同故意犯罪”“共同过失犯罪”“应当负刑事责任”的认定、
数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalJointCrimeDefinition

open CnLaw CnLaw.Organization

/-! ## 一、第25条第一款：共同犯罪的成立 -/

@[legal_model] structure JointCrimeFacts where
  /-- 二人以上。 -/
  twoOrMorePersons : FactStatus
  /-- 共同故意犯罪。 -/
  jointIntentionalCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25JointCrime :
    LegalModel (JointCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 25 "1"
       "共同犯罪是指二人以上共同故意犯罪。"
     methods := [.literal]
     conclusion := "二人以上 ∧ 共同故意犯罪的，第25条第一款共同犯罪成立；二要件之一不成立的不成立。"
     scopeNote := "只核第25条第一款共同犯罪的成立要件（二人以上 ∧ 共同故意犯罪）；共同犯罪人的分类与处罚原则不在本模型。"
     externalFacts := ["是否二人以上，是否共同故意犯罪。"] },
   fun f => f.twoOrMorePersons.and f.jointIntentionalCrime⟩

theorem art25_joint_crime_iff (f : JointCrimeFacts) :
    art25JointCrime.expected f = .established ↔
      f.twoOrMorePersons = .established ∧ f.jointIntentionalCrime = .established := by
  unfold art25JointCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art25_joint_crime_negated_iff (f : JointCrimeFacts) :
    art25JointCrime.expected f = .negated ↔
      f.twoOrMorePersons = .negated ∨ f.jointIntentionalCrime = .negated := by
  unfold art25JointCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art25_joint_crime_edges :
    art25JointCrime.expected ⟨.established, .established⟩ = .established ∧
    art25JointCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art25JointCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art25JointCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第25条第二款：共同过失犯罪不以共同犯罪论处 -/

@[legal_model] structure JointNegligentCrimeFacts where
  /-- 二人以上。 -/
  twoOrMorePersons : FactStatus
  /-- 共同过失犯罪。 -/
  jointNegligentCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25JointNegligentExclusion :
    LegalModel (JointNegligentCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 25 "2"
       "二人以上共同过失犯罪，不以共同犯罪论处；应当负刑事责任的，按照他们所犯的罪分别处罚。"
     methods := [.literal]
     conclusion := "二人以上 ∧ 共同过失犯罪的，第25条第二款不以共同犯罪论处（排除共同犯罪）；二要件之一不成立的不成立。"
     scopeNote := "只核第25条第二款共同过失犯罪不以共同犯罪论处的排除要件；“应当负刑事责任的，按照他们所犯的罪分别处罚”的分别处罚裁量不在本模型。"
     externalFacts := ["是否二人以上，是否共同过失犯罪。"] },
   fun f => f.twoOrMorePersons.and f.jointNegligentCrime⟩

theorem art25_joint_negligent_exclusion_iff (f : JointNegligentCrimeFacts) :
    art25JointNegligentExclusion.expected f = .established ↔
      f.twoOrMorePersons = .established ∧ f.jointNegligentCrime = .established := by
  unfold art25JointNegligentExclusion
  simp only [FactStatus.and_eq_established_iff]

theorem art25_joint_negligent_exclusion_negated_iff (f : JointNegligentCrimeFacts) :
    art25JointNegligentExclusion.expected f = .negated ↔
      f.twoOrMorePersons = .negated ∨ f.jointNegligentCrime = .negated := by
  unfold art25JointNegligentExclusion
  simp only [FactStatus.and_eq_negated_iff]

theorem art25_joint_negligent_exclusion_edges :
    art25JointNegligentExclusion.expected ⟨.established, .established⟩ = .established ∧
    art25JointNegligentExclusion.expected ⟨.negated, .established⟩ = .negated ∧
    art25JointNegligentExclusion.expected ⟨.established, .negated⟩ = .negated ∧
    art25JointNegligentExclusion.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art25JointCrime.reading.source.provision.article.base,
        art25JointCrime.reading.source.provision.paragraph),
      (art25JointNegligentExclusion.reading.source.provision.article.base,
        art25JointNegligentExclusion.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(25, "1"), (25, "2")] := rfl

end CnLaw.Semantics.CriminalJointCrimeDefinition
