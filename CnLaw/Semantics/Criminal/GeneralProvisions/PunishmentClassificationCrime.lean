import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三十二条：刑罚分为主刑和附加刑

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第三十二条：

刑罚分为主刑和附加刑。

本模块核验第32条刑罚分类的二分：属于主刑或者属于附加刑的，第32条刑罚分类成立；二者均不成立的不属于本法规定的刑罚分类（可适用“或者”的成立与否定刻画）。
主刑的具体种类（第33条）与附加刑的具体种类（第34条）的认定不在本模型。

本模块不认定立法缺陷。“属于主刑”“属于附加刑”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPunishmentClassification

open CnLaw CnLaw.Organization

/-! ## 第32条：刑罚分为主刑和附加刑 -/

@[legal_model] structure PunishmentClassificationFacts where
  /-- 属于主刑。 -/
  isPrincipalPunishment : FactStatus
  /-- 属于附加刑。 -/
  isSupplementaryPunishment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32Classification :
    LegalModel (PunishmentClassificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 32 "1"
       "刑罚分为主刑和附加刑。"
     methods := [.literal]
     conclusion := "属于主刑或者属于附加刑的，第32条刑罚分类成立；二者均不成立的不属于本法规定的刑罚分类。"
     scopeNote := "只核第32条“刑罚分为主刑和附加刑”的二分刻画：“属于主刑”“属于附加刑”的认定（第33条、第34条）由外部事实或有权解释核定。"
     externalFacts := ["是否属于主刑，是否属于附加刑。"] },
   fun f => f.isPrincipalPunishment.or f.isSupplementaryPunishment⟩

theorem art32_classification_iff (f : PunishmentClassificationFacts) :
    art32Classification.expected f = .established ↔
      f.isPrincipalPunishment = .established ∨
        f.isSupplementaryPunishment = .established := by
  unfold art32Classification
  simp only [FactStatus.or_eq_established_iff]

theorem art32_classification_negated_iff (f : PunishmentClassificationFacts) :
    art32Classification.expected f = .negated ↔
      f.isPrincipalPunishment = .negated ∧
        f.isSupplementaryPunishment = .negated := by
  unfold art32Classification
  simp only [FactStatus.or_eq_negated_iff]

theorem art32_classification_edges :
    art32Classification.expected ⟨.established, .negated⟩ = .established ∧
    art32Classification.expected ⟨.negated, .established⟩ = .established ∧
    art32Classification.expected ⟨.negated, .negated⟩ = .negated ∧
    art32Classification.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art32Classification.expected ⟨.negated, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art32Classification.reading.source.provision.article.base,
        art32Classification.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(32, "1")] := rfl

end CnLaw.Semantics.CriminalPunishmentClassification
