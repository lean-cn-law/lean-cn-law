import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国涉外民事关系法律适用法》第一条：立法目的

现行《中华人民共和国涉外民事关系法律适用法》（`cn_03_022`，2010-10-28 通过，2011-04-01 施行）第一条：

为了明确涉外民事关系的法律适用，合理解决涉外民事争议，维护当事人的合法权益，制定本法。

本模块核验第1条：明确涉外民事关系的法律适用 ∧ 合理解决涉外民事争议 ∧ 维护当事人的合法权益 → 第1条要求成立。
上述目的的实现及具体认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.ForeignRelated.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 明确涉外民事关系的法律适用。 -/
  clarifyLawApplicationForForeignRelatedCivilRelations : FactStatus
  /-- 合理解决涉外民事争议。 -/
  reasonablyResolveForeignRelatedCivilDisputes : FactStatus
  /-- 维护当事人的合法权益。 -/
  protectPartiesLawfulRightsAndInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_022", "2010-10-28"⟩ 1 "1"
       "为了明确涉外民事关系的法律适用，合理解决涉外民事争议，维护当事人的合法权益，制定本法。"
     methods := [.literal]
     conclusion := "明确涉外民事关系的法律适用 ∧ 合理解决涉外民事争议 ∧ 维护当事人的合法权益的，第1条要求成立；三项目的之一不成立的不成立。"
     scopeNote := "只核第1条三项目的：明确法律适用、合理解决争议与维护合法权益的认定由外部事实或有权解释核定。"
     externalFacts := ["是否明确涉外民事关系的法律适用，是否合理解决涉外民事争议，是否维护当事人的合法权益。"] },
   fun f =>
     (f.clarifyLawApplicationForForeignRelatedCivilRelations.and
        f.reasonablyResolveForeignRelatedCivilDisputes).and
        f.protectPartiesLawfulRightsAndInterests⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.clarifyLawApplicationForForeignRelatedCivilRelations = .established ∧
        f.reasonablyResolveForeignRelatedCivilDisputes = .established ∧
        f.protectPartiesLawfulRightsAndInterests = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.clarifyLawApplicationForForeignRelatedCivilRelations = .negated ∨
        f.reasonablyResolveForeignRelatedCivilDisputes = .negated ∨
        f.protectPartiesLawfulRightsAndInterests = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Procedural.ForeignRelated.Purpose
