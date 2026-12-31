import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第八十五条：假释考验期满

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第八十五条：

对假释的犯罪分子，在假释考验期限内，依法实行社区矫正，如果没有本法第八十六条规定的情形，假释考验期满，就认为原判刑罚已经执行完毕，并公开予以宣告。

本模块核验第85条假释考验期满的法律后果要件：假释考验期满 ∧ 没有本法第八十六条规定的情形 → 认为原判刑罚已经执行完毕。
假释考验期限内依法实行社区矫正的内容与执行、公开宣告的程序，第86条撤销假释的情形（另有模块），不在本模型。

本模块不认定立法缺陷。“假释考验期满”“本法第八十六条规定的情形”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalParoleCompletion

open CnLaw CnLaw.Organization

/-! ## 第85条：假释考验期满的要件 -/

@[legal_model] structure ParoleCompletionFacts where
  /-- 假释考验期满。 -/
  parolePeriodExpires : FactStatus
  /-- 没有本法第八十六条规定的情形。 -/
  noArticle86Circumstance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art85ParoleCompletion :
    LegalModel (ParoleCompletionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 85 "1"
       "对假释的犯罪分子，在假释考验期限内，依法实行社区矫正，如果没有本法第八十六条规定的情形，假释考验期满，就认为原判刑罚已经执行完毕，并公开予以宣告。"
     methods := [.literal]
     conclusion := "假释考验期满 ∧ 没有本法第八十六条规定的情形的，第85条认为原判刑罚已经执行完毕；二要件之一不成立的不成立。"
     scopeNote := "只核第85条假释考验期满的法律后果要件：“假释考验期满”“本法第八十六条规定的情形”的认定由外部事实或有权解释核定；社区矫正的具体内容与公开宣告程序不在本模型。"
     externalFacts := ["假释考验期是否期满，是否没有本法第八十六条规定的情形。"] },
   fun f => f.parolePeriodExpires.and f.noArticle86Circumstance⟩

theorem art85_parole_completion_iff (f : ParoleCompletionFacts) :
    art85ParoleCompletion.expected f = .established ↔
      f.parolePeriodExpires = .established ∧ f.noArticle86Circumstance = .established := by
  unfold art85ParoleCompletion
  simp only [FactStatus.and_eq_established_iff]

theorem art85_parole_completion_negated_iff (f : ParoleCompletionFacts) :
    art85ParoleCompletion.expected f = .negated ↔
      f.parolePeriodExpires = .negated ∨ f.noArticle86Circumstance = .negated := by
  unfold art85ParoleCompletion
  simp only [FactStatus.and_eq_negated_iff]

theorem art85_parole_completion_edges :
    art85ParoleCompletion.expected ⟨.established, .established⟩ = .established ∧
    art85ParoleCompletion.expected ⟨.negated, .established⟩ = .negated ∧
    art85ParoleCompletion.expected ⟨.established, .negated⟩ = .negated ∧
    art85ParoleCompletion.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art85ParoleCompletion.reading.source.provision.article.base,
        art85ParoleCompletion.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(85, "1")] := rfl

end CnLaw.Semantics.CriminalParoleCompletion
