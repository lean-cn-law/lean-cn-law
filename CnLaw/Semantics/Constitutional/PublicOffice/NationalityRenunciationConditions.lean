import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第十条：中国公民退出中国国籍的条件

现行《中华人民共和国国籍法》（`cn_02_005`，1980-09-10 公布施行）第十条：

中国公民具有下列条件之一的，可以经申请批准退出中国国籍：

一、外国人的近亲属；

二、定居在外国的；

三、有其它正当理由。

本模块核验第10条：中国公民 ∧ 具有下列三条件之一（外国人的近亲属／定居在外国的／有其它正当理由）∧ 经申请批准退出中国国籍 → 第10条要求成立。
各项条件的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions

open CnLaw CnLaw.Organization

@[legal_model] structure NationalityRenunciationConditionsFacts where
  /-- 中国公民。 -/
  chineseCitizen : FactStatus
  /-- 具有第10条列举三条件之一：外国人的近亲属／定居在外国的／有其它正当理由。 -/
  hasOneOfArticle10ListedConditions : FactStatus
  /-- 经申请批准退出中国国籍。 -/
  renunciationApplicationApproved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10RenunciationConditions :
    LegalModel (NationalityRenunciationConditionsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_005", "1980-09-10"⟩ 10 "1"
       "中国公民具有下列条件之一的，可以经申请批准退出中国国籍：\n一、外国人的近亲属；\n二、定居在外国的；\n三、有其它正当理由。"
     methods := [.literal]
     conclusion := "中国公民 ∧ 具有第10条列举三条件之一 ∧ 经申请批准退出中国国籍的，第10条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第10条三要件：三条件作为“之一”整体核定；中国公民身份、亲属或定居等条件的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国公民，是否具有外国人的近亲属或定居在外国的或有其它正当理由之一，是否经申请批准退出中国国籍。"] },
   fun f =>
     (f.chineseCitizen.and
        f.hasOneOfArticle10ListedConditions).and
        f.renunciationApplicationApproved⟩

theorem art10_renunciation_conditions_iff (f : NationalityRenunciationConditionsFacts) :
    art10RenunciationConditions.expected f = .established ↔
      (f.chineseCitizen = .established ∧
        f.hasOneOfArticle10ListedConditions = .established ∧
        f.renunciationApplicationApproved = .established) := by
  unfold art10RenunciationConditions
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art10_renunciation_conditions_negated_iff (f : NationalityRenunciationConditionsFacts) :
    art10RenunciationConditions.expected f = .negated ↔
      (f.chineseCitizen = .negated ∨
        f.hasOneOfArticle10ListedConditions = .negated ∨
        f.renunciationApplicationApproved = .negated) := by
  unfold art10RenunciationConditions
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art10_renunciation_conditions_edges :
    art10RenunciationConditions.expected ⟨.established, .established, .established⟩ = .established ∧
    art10RenunciationConditions.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art10RenunciationConditions.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art10RenunciationConditions.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art10RenunciationConditions.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art10RenunciationConditions.reading.source.provision.article.base,
        art10RenunciationConditions.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(10, "1")] := rfl

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions
