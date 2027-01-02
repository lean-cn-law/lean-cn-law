import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三十三条：主刑的种类

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第三十三条：

主刑的种类如下：

（一）管制；

（二）拘役；

（三）有期徒刑；

（四）无期徒刑；

（五）死刑。

本模块核验第33条主刑的五种种类：属于管制、拘役、有期徒刑、无期徒刑、死刑之一的，属于主刑。
各主刑的期限、执行与适用条件不在本模型。

本模块不认定立法缺陷。“管制”“拘役”“有期徒刑”“无期徒刑”“死刑”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPrincipalPunishments

open CnLaw CnLaw.Organization

/-! ## 第33条：主刑的五种种类 -/

@[legal_model] structure PrincipalPunishmentFacts where
  /-- （一）管制。 -/
  isPublicSurveillance : FactStatus
  /-- （二）拘役。 -/
  isCriminalDetention : FactStatus
  /-- （三）有期徒刑。 -/
  isFixedTermImprisonment : FactStatus
  /-- （四）无期徒刑。 -/
  isLifeImprisonment : FactStatus
  /-- （五）死刑。 -/
  isDeathPenalty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33PrincipalPunishments :
    LegalModel (PrincipalPunishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 33 "1"
       "主刑的种类如下：（一）管制；（二）拘役；（三）有期徒刑；（四）无期徒刑；（五）死刑。"
     methods := [.literal]
     conclusion := "属于管制、拘役、有期徒刑、无期徒刑、死刑之一的，属于第33条主刑；五种均不成立的不属于。"
     scopeNote := "只核第33条主刑的五种种类：“管制”“拘役”“有期徒刑”“无期徒刑”“死刑”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于管制、拘役、有期徒刑、无期徒刑、死刑之一。"] },
   fun f =>
     ((((f.isPublicSurveillance.or f.isCriminalDetention).or
       f.isFixedTermImprisonment).or f.isLifeImprisonment).or
       f.isDeathPenalty)⟩

theorem art33_principal_punishments_iff (f : PrincipalPunishmentFacts) :
    art33PrincipalPunishments.expected f = .established ↔
      (f.isPublicSurveillance = .established ∨
        f.isCriminalDetention = .established ∨
        f.isFixedTermImprisonment = .established ∨
        f.isLifeImprisonment = .established ∨
        f.isDeathPenalty = .established) := by
  unfold art33PrincipalPunishments
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art33_principal_punishments_negated_iff (f : PrincipalPunishmentFacts) :
    art33PrincipalPunishments.expected f = .negated ↔
      (f.isPublicSurveillance = .negated ∧
        f.isCriminalDetention = .negated ∧
        f.isFixedTermImprisonment = .negated ∧
        f.isLifeImprisonment = .negated ∧
        f.isDeathPenalty = .negated) := by
  unfold art33PrincipalPunishments
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art33_principal_punishments_edges :
    art33PrincipalPunishments.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art33PrincipalPunishments.expected ⟨.negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art33PrincipalPunishments.expected ⟨.negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art33PrincipalPunishments.expected ⟨.negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art33PrincipalPunishments.expected ⟨.negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art33PrincipalPunishments.expected ⟨.negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art33PrincipalPunishments.expected ⟨.undetermined, .negated, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art33PrincipalPunishments.reading.source.provision.article.base,
        art33PrincipalPunishments.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(33, "1")] := rfl

end CnLaw.Semantics.CriminalPrincipalPunishments
