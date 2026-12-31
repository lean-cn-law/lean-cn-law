import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第十一条：退出中国国籍的效力

现行《中华人民共和国国籍法》（`cn_02_005`，1980-09-10 公布施行）第十一条：

申请退出中国国籍获得批准的，即丧失中国国籍。

本模块核验第11条：申请退出中国国籍获得批准 ∧ 即丧失中国国籍 → 第11条要求成立。
批准与丧失国籍的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationEffect

open CnLaw CnLaw.Organization

@[legal_model] structure NationalityRenunciationEffectFacts where
  /-- 申请退出中国国籍获得批准。 -/
  renunciationApplicationApproved : FactStatus
  /-- 即丧失中国国籍。 -/
  immediatelyLosesChineseNationality : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11RenunciationEffect :
    LegalModel (NationalityRenunciationEffectFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_005", "1980-09-10"⟩ 11 "1"
       "申请退出中国国籍获得批准的，即丧失中国国籍。"
     methods := [.literal]
     conclusion := "申请退出中国国籍获得批准 ∧ 即丧失中国国籍的，第11条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第11条两要件：退出批准与即丧失中国国籍的认定由外部事实或有权解释核定。"
     externalFacts := ["是否申请退出中国国籍获得批准，是否即丧失中国国籍。"] },
   fun f =>
     f.renunciationApplicationApproved.and
       f.immediatelyLosesChineseNationality⟩

theorem art11_renunciation_effect_iff (f : NationalityRenunciationEffectFacts) :
    art11RenunciationEffect.expected f = .established ↔
      (f.renunciationApplicationApproved = .established ∧
        f.immediatelyLosesChineseNationality = .established) := by
  unfold art11RenunciationEffect
  simp only [FactStatus.and_eq_established_iff]

theorem art11_renunciation_effect_negated_iff (f : NationalityRenunciationEffectFacts) :
    art11RenunciationEffect.expected f = .negated ↔
      (f.renunciationApplicationApproved = .negated ∨
        f.immediatelyLosesChineseNationality = .negated) := by
  unfold art11RenunciationEffect
  simp only [FactStatus.and_eq_negated_iff]

theorem art11_renunciation_effect_edges :
    art11RenunciationEffect.expected ⟨.established, .established⟩ = .established ∧
    art11RenunciationEffect.expected ⟨.negated, .established⟩ = .negated ∧
    art11RenunciationEffect.expected ⟨.established, .negated⟩ = .negated ∧
    art11RenunciationEffect.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11RenunciationEffect.reading.source.provision.article.base,
        art11RenunciationEffect.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(11, "1")] := rfl

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationEffect
