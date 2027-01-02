import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第六十六条：特别累犯

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第六十六条：

危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪的犯罪分子，在刑罚执行完毕或者赦免以后，在任何时候再犯上述任一类罪的，都以累犯论处。

本模块按「构成要件 → 以累犯论处」核验第66条：
构成要件为“前罪属于危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪 ∧ 在刑罚执行完毕或者赦免以后 ∧ 在任何时候再犯上述任一类罪”；
满足三要件的，以累犯论处（与第65条一般累犯的“五年以内”时间限制不同，本条不设时间限制）。
第65条一般累犯与第67条自首、第68条立功不在本模型。

本模块不认定立法缺陷。“危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪”“刑罚执行完毕或者赦免”“再犯上述任一类罪”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSpecialRecidivism

open CnLaw CnLaw.Organization

/-! ## 第66条：特别累犯的构成要件 -/

@[legal_model] structure SpecialRecidivismFacts where
  /-- 前罪属于危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪。 -/
  priorListedCategoryCrime : FactStatus
  /-- 在刑罚执行完毕或者赦免以后。 -/
  punishmentExecutedOrPardoned : FactStatus
  /-- 在任何时候再犯上述任一类罪。 -/
  commitsListedCategoryCrimeAgain : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66SpecialRecidivism :
    LegalModel (SpecialRecidivismFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 66 "1"
       "危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪的犯罪分子，在刑罚执行完毕或者赦免以后，在任何时候再犯上述任一类罪的，都以累犯论处。"
     methods := [.literal]
     conclusion := "前罪属于危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪 ∧ 在刑罚执行完毕或者赦免以后 ∧ 在任何时候再犯上述任一类罪的，第66条以特别累犯论处；三要件之一不成立的不成立。"
     scopeNote := "只核第66条特别累犯的要件：“危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪”“刑罚执行完毕或者赦免”“再犯上述任一类罪”的认定由外部事实或有权解释核定。"
     assumptions := ["“在任何时候”表示本条不设时间限制。"]
     externalFacts := ["前罪是否属于所列三类犯罪之一，是否在刑罚执行完毕或者赦免以后，是否再犯所列任一类罪。"] },
   fun f =>
     (f.priorListedCategoryCrime.and f.punishmentExecutedOrPardoned).and
       f.commitsListedCategoryCrimeAgain⟩

theorem art66_special_recidivism_iff (f : SpecialRecidivismFacts) :
    art66SpecialRecidivism.expected f = .established ↔
      (f.priorListedCategoryCrime = .established ∧
        f.punishmentExecutedOrPardoned = .established ∧
        f.commitsListedCategoryCrimeAgain = .established) := by
  unfold art66SpecialRecidivism
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art66_special_recidivism_negated_iff (f : SpecialRecidivismFacts) :
    art66SpecialRecidivism.expected f = .negated ↔
      (f.priorListedCategoryCrime = .negated ∨
        f.punishmentExecutedOrPardoned = .negated ∨
        f.commitsListedCategoryCrimeAgain = .negated) := by
  unfold art66SpecialRecidivism
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art66_special_recidivism_edges :
    art66SpecialRecidivism.expected ⟨.established, .established, .established⟩ = .established ∧
    art66SpecialRecidivism.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art66SpecialRecidivism.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art66SpecialRecidivism.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art66SpecialRecidivism.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art66SpecialRecidivism.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art66SpecialRecidivism.reading.source.provision.article.base,
        art66SpecialRecidivism.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(66, "1")] := rfl

end CnLaw.Semantics.CriminalSpecialRecidivism
