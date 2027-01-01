import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国律师法》第六十五条：施行日期

现行《中华人民共和国律师法》（`cn_04_027`，2026-08-28 第四次修正，2026-09-01 施行）第六十五条：

本法自2008年6月1日起施行。

本模块核验第65条：本法自2008年6月1日起施行的，第65条要求成立。
施行日期的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerCommencement

open CnLaw CnLaw.Organization

@[legal_model] structure LawyerCommencementFacts where
  /-- 本法自2008年6月1日起施行。 -/
  lawTakesEffectOn2008Jun1 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65LawyerCommencement :
    LegalModel (LawyerCommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 65 "1"
       "本法自2008年6月1日起施行。"
     methods := [.literal]
     conclusion := "本法自2008年6月1日起施行的，第65条要求成立；否则不成立。"
     scopeNote := "只核第65条施行日期要件；日期效力由外部事实或有权解释核定。"
     externalFacts := ["本法是否自2008年6月1日起施行。"] },
   fun f => f.lawTakesEffectOn2008Jun1⟩

theorem art65_lawyer_commencement_iff (f : LawyerCommencementFacts) :
    art65LawyerCommencement.expected f = .established ↔
      f.lawTakesEffectOn2008Jun1 = .established := by
  unfold art65LawyerCommencement
  rfl

theorem art65_lawyer_commencement_negated_iff (f : LawyerCommencementFacts) :
    art65LawyerCommencement.expected f = .negated ↔
      f.lawTakesEffectOn2008Jun1 = .negated := by
  unfold art65LawyerCommencement
  rfl

theorem art65_lawyer_commencement_edges :
    art65LawyerCommencement.expected ⟨.established⟩ = .established ∧
    art65LawyerCommencement.expected ⟨.negated⟩ = .negated ∧
    art65LawyerCommencement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art65LawyerCommencement.reading.source.provision.article.base,
        art65LawyerCommencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(65, "1")] := rfl

end CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerCommencement
