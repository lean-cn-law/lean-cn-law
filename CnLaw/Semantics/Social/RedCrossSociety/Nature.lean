import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第二条：中国红十字会的性质

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第二条：

中国红十字会是中华人民共和国统一的红十字组织，是从事人道主义工作的社会救助团体。

本模块核验第2条：中华人民共和国统一的红十字组织 ∧ 从事人道主义工作的社会救助团体 → 第2条要求成立。
上述性质的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.Nature

open CnLaw CnLaw.Organization

@[legal_model] structure RedCrossNatureFacts where
  /-- 中国红十字会是中华人民共和国统一的红十字组织。 -/
  unifiedRedCrossOrganizationOfPRC : FactStatus
  /-- 从事人道主义工作的社会救助团体。 -/
  socialReliefGroupEngagedInHumanitarianWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2RedCrossNature :
    LegalModel (RedCrossNatureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 2 "1"
       "中国红十字会是中华人民共和国统一的红十字组织，是从事人道主义工作的社会救助团体。"
     methods := [.literal]
     conclusion := "中国红十字会是中华人民共和国统一的红十字组织 ∧ 从事人道主义工作的社会救助团体的，第2条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第2条两要件：统一红十字组织与社会救助团体性质的认定由外部事实或有权解释核定。"
     externalFacts := ["中国红十字会是否为中华人民共和国统一的红十字组织，是否为从事人道主义工作的社会救助团体。"] },
   fun f =>
     f.unifiedRedCrossOrganizationOfPRC.and
       f.socialReliefGroupEngagedInHumanitarianWork⟩

theorem art2_red_cross_nature_iff (f : RedCrossNatureFacts) :
    art2RedCrossNature.expected f = .established ↔
      (f.unifiedRedCrossOrganizationOfPRC = .established ∧
        f.socialReliefGroupEngagedInHumanitarianWork = .established) := by
  unfold art2RedCrossNature
  simp only [FactStatus.and_eq_established_iff]

theorem art2_red_cross_nature_negated_iff (f : RedCrossNatureFacts) :
    art2RedCrossNature.expected f = .negated ↔
      (f.unifiedRedCrossOrganizationOfPRC = .negated ∨
        f.socialReliefGroupEngagedInHumanitarianWork = .negated) := by
  unfold art2RedCrossNature
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_red_cross_nature_edges :
    art2RedCrossNature.expected ⟨.established, .established⟩ = .established ∧
    art2RedCrossNature.expected ⟨.negated, .established⟩ = .negated ∧
    art2RedCrossNature.expected ⟨.established, .negated⟩ = .negated ∧
    art2RedCrossNature.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2RedCrossNature.reading.source.provision.article.base,
        art2RedCrossNature.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.Nature
