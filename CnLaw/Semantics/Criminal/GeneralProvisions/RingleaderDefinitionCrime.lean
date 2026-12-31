import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第九十七条：首要分子的定义

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第九十七条：

本法所称首要分子，是指在犯罪集团或者聚众犯罪中起组织、策划、指挥作用的犯罪分子。

本模块核验第97条首要分子的两项要件：在犯罪集团或者聚众犯罪中，起组织、策划、指挥作用的，属于首要分子。
“犯罪集团”“聚众犯罪”“组织、策划、指挥作用”的具体认定，第26条犯罪集团规定，第97条在各分则条文中的适用，均不在本模型。

本模块不认定立法缺陷。“犯罪集团或者聚众犯罪”“起组织、策划、指挥作用”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalRingleaderDefinition

open CnLaw CnLaw.Organization

/-! ## 第97条：首要分子的要件 -/

@[legal_model] structure RingleaderFacts where
  /-- 在犯罪集团或者聚众犯罪中。 -/
  inCriminalGroupOrGatheringCrime : FactStatus
  /-- 起组织、策划、指挥作用（聚合条文明列的三种作用）。 -/
  playsOrganizingPlanningOrDirectingRole : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art97Ringleader :
    LegalModel (RingleaderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 97 "1"
       "本法所称首要分子，是指在犯罪集团或者聚众犯罪中起组织、策划、指挥作用的犯罪分子。"
     methods := [.literal]
     conclusion := "在犯罪集团或者聚众犯罪中 ∧ 起组织、策划、指挥作用的，属于第97条首要分子；二要件之一不成立的不属于。"
     scopeNote := "只核第97条首要分子的两项要件：“犯罪集团或者聚众犯罪”“起组织、策划、指挥作用”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在犯罪集团或者聚众犯罪中，是否起组织、策划、指挥作用。"] },
   fun f =>
     f.inCriminalGroupOrGatheringCrime.and f.playsOrganizingPlanningOrDirectingRole⟩

theorem art97_ringleader_iff (f : RingleaderFacts) :
    art97Ringleader.expected f = .established ↔
      f.inCriminalGroupOrGatheringCrime = .established ∧
        f.playsOrganizingPlanningOrDirectingRole = .established := by
  unfold art97Ringleader
  simp only [FactStatus.and_eq_established_iff]

theorem art97_ringleader_negated_iff (f : RingleaderFacts) :
    art97Ringleader.expected f = .negated ↔
      f.inCriminalGroupOrGatheringCrime = .negated ∨
        f.playsOrganizingPlanningOrDirectingRole = .negated := by
  unfold art97Ringleader
  simp only [FactStatus.and_eq_negated_iff]

theorem art97_ringleader_edges :
    art97Ringleader.expected ⟨.established, .established⟩ = .established ∧
    art97Ringleader.expected ⟨.negated, .established⟩ = .negated ∧
    art97Ringleader.expected ⟨.established, .negated⟩ = .negated ∧
    art97Ringleader.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art97Ringleader.reading.source.provision.article.base,
        art97Ringleader.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(97, "1")] := rfl

end CnLaw.Semantics.CriminalRingleaderDefinition
