import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第三十六条：施行日期

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第三十六条：

本法自公布之日起施行。

本模块核验第36条：本法自公布之日起施行的，第36条要求成立。
公布日期与施行日期的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.Commencement

open CnLaw CnLaw.Organization

@[legal_model] structure CommencementFacts where
  /-- 本法自公布之日起施行。 -/
  lawTakesEffectFromDateOfPromulgation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_015", "2009-08-27"⟩ 36 "1"
       "本法自公布之日起施行。"
     methods := [.literal]
     conclusion := "本法自公布之日起施行的，第36条要求成立；否则不成立。"
     scopeNote := "只核第36条施行日期要件：公布日期与施行日期认定由外部事实或有权解释核定。"
     externalFacts := ["本法是否自公布之日起施行。"] },
   fun f => f.lawTakesEffectFromDateOfPromulgation⟩

theorem art36_commencement_iff (f : CommencementFacts) :
    art36Commencement.expected f = .established ↔
      f.lawTakesEffectFromDateOfPromulgation = .established := by
  unfold art36Commencement
  rfl

theorem art36_commencement_negated_iff (f : CommencementFacts) :
    art36Commencement.expected f = .negated ↔
      f.lawTakesEffectFromDateOfPromulgation = .negated := by
  unfold art36Commencement
  rfl

theorem art36_commencement_edges :
    art36Commencement.expected ⟨.established⟩ = .established ∧
    art36Commencement.expected ⟨.negated⟩ = .negated ∧
    art36Commencement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art36Commencement.reading.source.provision.article.base,
        art36Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(36, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.Commencement
