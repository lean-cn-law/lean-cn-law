import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第十五条：黑土地生态保护与周边环境修复

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第十五条：

县级以上人民政府应当加强黑土地生态保护和黑土地周边林地、草原、湿地的保护修复，推动荒山荒坡治理，提升自然生态系统涵养水源、保持水土、防风固沙、维护生物多样性等生态功能，维持有利于黑土地保护的自然生态环境。

本模块核验第15条四项要求：加强黑土地生态保护及周边林地草原湿地保护修复、推动荒山荒坡治理、提升自然生态系统生态功能、维持有利于黑土地保护的自然生态环境。
本模块不认定立法缺陷；保护修复、治理、生态功能及自然生态环境的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.EcologicalProtection

open CnLaw CnLaw.Organization

@[legal_model] structure Art15Facts where
  /-- 加强黑土地生态保护和黑土地周边林地、草原、湿地的保护修复。 -/
  strengthensBlackSoilEcologicalProtectionAndSurroundingForestGrasslandWetlandRestoration : FactStatus
  /-- 推动荒山荒坡治理。 -/
  promotesGovernanceOfBarrenHillsAndSlopes : FactStatus
  /-- 提升自然生态系统涵养水源、保持水土、防风固沙、维护生物多样性等生态功能。 -/
  improvesNaturalEcosystemEcologicalFunctionsIncludingWaterSoilWindAndBiodiversityFunctions : FactStatus
  /-- 维持有利于黑土地保护的自然生态环境。 -/
  maintainsNaturalEcologicalEnvironmentConduciveToBlackSoilProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15 :
    LegalModel (Art15Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 15 "1"
       "县级以上人民政府应当加强黑土地生态保护和黑土地周边林地、草原、湿地的保护修复，推动荒山荒坡治理，提升自然生态系统涵养水源、保持水土、防风固沙、维护生物多样性等生态功能，维持有利于黑土地保护的自然生态环境。"
     methods := [.literal]
     conclusion := "第15条四项要求全部成立的，第15条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第15条四项要求：生态保护与周边林地草原湿地保护修复、荒山荒坡治理、生态功能提升及自然生态环境维持的认定由外部事实或有权解释核定；县级以上人民政府为责任主体，不另作主体类型门控；“等生态功能”为不穷尽列举。"
     externalFacts := ["是否加强黑土地生态保护和周边林地草原湿地保护修复", "是否推动荒山荒坡治理", "是否提升自然生态系统生态功能", "是否维持有利于黑土地保护的自然生态环境"] },
   fun f =>
     (f.strengthensBlackSoilEcologicalProtectionAndSurroundingForestGrasslandWetlandRestoration.and
        f.promotesGovernanceOfBarrenHillsAndSlopes).and
        (f.improvesNaturalEcosystemEcologicalFunctionsIncludingWaterSoilWindAndBiodiversityFunctions.and
          f.maintainsNaturalEcologicalEnvironmentConduciveToBlackSoilProtection)⟩

theorem art15_iff (f : Art15Facts) :
    art15.expected f = .established ↔
      (f.strengthensBlackSoilEcologicalProtectionAndSurroundingForestGrasslandWetlandRestoration = .established ∧
        f.promotesGovernanceOfBarrenHillsAndSlopes = .established ∧
        f.improvesNaturalEcosystemEcologicalFunctionsIncludingWaterSoilWindAndBiodiversityFunctions = .established ∧
        f.maintainsNaturalEcologicalEnvironmentConduciveToBlackSoilProtection = .established) := by
  unfold art15
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art15_negated_iff (f : Art15Facts) :
    art15.expected f = .negated ↔
      (f.strengthensBlackSoilEcologicalProtectionAndSurroundingForestGrasslandWetlandRestoration = .negated ∨
        f.promotesGovernanceOfBarrenHillsAndSlopes = .negated ∨
        f.improvesNaturalEcosystemEcologicalFunctionsIncludingWaterSoilWindAndBiodiversityFunctions = .negated ∨
        f.maintainsNaturalEcologicalEnvironmentConduciveToBlackSoilProtection = .negated) := by
  unfold art15
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art15_edges :
    art15.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art15.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art15.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art15.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art15.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art15.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art15.reading.source.provision.article.base,
      art15.reading.source.provision.paragraph) = (15, "1") := rfl

end CnLaw.Semantics.BlackSoil.EcologicalProtection
