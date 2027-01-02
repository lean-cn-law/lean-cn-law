import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第九条：自愿取得外国国籍自动丧失中国国籍

现行《中华人民共和国国籍法》（`cn_02_005`，1980-09-10 公布施行）第九条：

定居外国的中国公民，自愿加入或取得外国国籍的，即自动丧失中国国籍。

本模块核验第9条：定居外国的中国公民 ∧ 自愿加入或取得外国国籍 ∧ 自动丧失中国国籍 → 第9条要求成立。
定居、自愿取得与自动丧失的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityAutomaticLoss

open CnLaw CnLaw.Organization

@[legal_model] structure NationalityAutomaticLossFacts where
  /-- 定居外国的中国公民。 -/
  chineseCitizenSettledAbroad : FactStatus
  /-- 自愿加入或取得外国国籍。 -/
  voluntarilyAcquiresForeignNationality : FactStatus
  /-- 自动丧失中国国籍。 -/
  automaticallyLosesChineseNationality : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9NationalityAutomaticLoss :
    LegalModel (NationalityAutomaticLossFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_005", "1980-09-10"⟩ 9 "1"
       "定居外国的中国公民，自愿加入或取得外国国籍的，即自动丧失中国国籍。"
     methods := [.literal]
     conclusion := "定居外国的中国公民 ∧ 自愿加入或取得外国国籍 ∧ 自动丧失中国国籍的，第9条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第9条三要件：定居外国、自愿取得外国国籍与自动丧失中国国籍的认定由外部事实或有权解释核定。"
     externalFacts := ["是否定居外国的中国公民，是否自愿加入或取得外国国籍，是否自动丧失中国国籍。"] },
   fun f =>
     (f.chineseCitizenSettledAbroad.and
        f.voluntarilyAcquiresForeignNationality).and
        f.automaticallyLosesChineseNationality⟩

theorem art9_nationality_automatic_loss_iff (f : NationalityAutomaticLossFacts) :
    art9NationalityAutomaticLoss.expected f = .established ↔
      (f.chineseCitizenSettledAbroad = .established ∧
        f.voluntarilyAcquiresForeignNationality = .established ∧
        f.automaticallyLosesChineseNationality = .established) := by
  unfold art9NationalityAutomaticLoss
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art9_nationality_automatic_loss_negated_iff (f : NationalityAutomaticLossFacts) :
    art9NationalityAutomaticLoss.expected f = .negated ↔
      (f.chineseCitizenSettledAbroad = .negated ∨
        f.voluntarilyAcquiresForeignNationality = .negated ∨
        f.automaticallyLosesChineseNationality = .negated) := by
  unfold art9NationalityAutomaticLoss
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art9_nationality_automatic_loss_edges :
    art9NationalityAutomaticLoss.expected ⟨.established, .established, .established⟩ = .established ∧
    art9NationalityAutomaticLoss.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art9NationalityAutomaticLoss.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art9NationalityAutomaticLoss.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art9NationalityAutomaticLoss.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art9NationalityAutomaticLoss.reading.source.provision.article.base,
        art9NationalityAutomaticLoss.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(9, "1")] := rfl

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityAutomaticLoss
