import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三十四条：附加刑的种类

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第三十四条：

附加刑的种类如下：

（一）罚金；

（二）剥夺政治权利；

（三）没收财产。

本模块核验第34条附加刑的三种种类：属于罚金、剥夺政治权利、没收财产之一的，属于附加刑。
第35条对犯罪的外国人驱逐出境的规定、各附加刑的适用条件与幅度，不在本模型。

本模块不认定立法缺陷。“罚金”“剥夺政治权利”“没收财产”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSupplementaryPunishments

open CnLaw CnLaw.Organization

/-! ## 第34条：附加刑的三种种类 -/

@[legal_model] structure SupplementaryPunishmentFacts where
  /-- （一）罚金。 -/
  isFine : FactStatus
  /-- （二）剥夺政治权利。 -/
  isDeprivationOfPoliticalRights : FactStatus
  /-- （三）没收财产。 -/
  isConfiscationOfProperty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34SupplementaryPunishments :
    LegalModel (SupplementaryPunishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 34 "1"
       "附加刑的种类如下：（一）罚金；（二）剥夺政治权利；（三）没收财产。"
     methods := [.literal]
     conclusion := "属于罚金、剥夺政治权利、没收财产之一的，属于第34条附加刑；三种均不成立的不属于。"
     scopeNote := "只核第34条附加刑的三种种类：“罚金”“剥夺政治权利”“没收财产”的认定由外部事实或有权解释核定；附加刑独立适用与第35条驱逐出境不在本模型。"
     externalFacts := ["是否属于罚金、剥夺政治权利、没收财产之一。"] },
   fun f =>
     (f.isFine.or f.isDeprivationOfPoliticalRights).or
       f.isConfiscationOfProperty⟩

theorem art34_supplementary_punishments_iff (f : SupplementaryPunishmentFacts) :
    art34SupplementaryPunishments.expected f = .established ↔
      (f.isFine = .established ∨
        f.isDeprivationOfPoliticalRights = .established ∨
        f.isConfiscationOfProperty = .established) := by
  unfold art34SupplementaryPunishments
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art34_supplementary_punishments_negated_iff (f : SupplementaryPunishmentFacts) :
    art34SupplementaryPunishments.expected f = .negated ↔
      (f.isFine = .negated ∧
        f.isDeprivationOfPoliticalRights = .negated ∧
        f.isConfiscationOfProperty = .negated) := by
  unfold art34SupplementaryPunishments
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art34_supplementary_punishments_edges :
    art34SupplementaryPunishments.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art34SupplementaryPunishments.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art34SupplementaryPunishments.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art34SupplementaryPunishments.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art34SupplementaryPunishments.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art34SupplementaryPunishments.expected ⟨.undetermined, .negated, .established⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art34SupplementaryPunishments.reading.source.provision.article.base,
        art34SupplementaryPunishments.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(34, "1")] := rfl

end CnLaw.Semantics.CriminalSupplementaryPunishments
