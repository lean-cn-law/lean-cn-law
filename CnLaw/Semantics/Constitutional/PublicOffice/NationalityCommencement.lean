import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第十八条：施行日期与公布

现行《中华人民共和国国籍法》（`cn_02_005`，1980-09-10 公布施行）第十八条：

本法自公布之日起施行。

本模块核验第18条：本法自公布之日起施行的，第18条要求成立。
公布日期与施行日期的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityCommencement

open CnLaw CnLaw.Organization

@[legal_model] structure NationalityCommencementFacts where
  /-- 本法自公布之日起施行。 -/
  lawTakesEffectFromDateOfPromulgation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18NationalityCommencement :
    LegalModel (NationalityCommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_005", "1980-09-10"⟩ 18 "1"
       "本法自公布之日起施行。"
     methods := [.literal]
     conclusion := "本法自公布之日起施行的，第18条要求成立；否则不成立。"
     scopeNote := "只核第18条施行日期要件；公布日期与施行日期认定由外部事实或有权解释核定。"
     externalFacts := ["本法是否自公布之日起施行。"] },
   fun f => f.lawTakesEffectFromDateOfPromulgation⟩

theorem art18_nationality_commencement_iff (f : NationalityCommencementFacts) :
    art18NationalityCommencement.expected f = .established ↔
      f.lawTakesEffectFromDateOfPromulgation = .established := by
  unfold art18NationalityCommencement
  rfl

theorem art18_nationality_commencement_negated_iff (f : NationalityCommencementFacts) :
    art18NationalityCommencement.expected f = .negated ↔
      f.lawTakesEffectFromDateOfPromulgation = .negated := by
  unfold art18NationalityCommencement
  rfl

theorem art18_nationality_commencement_edges :
    art18NationalityCommencement.expected ⟨.established⟩ = .established ∧
    art18NationalityCommencement.expected ⟨.negated⟩ = .negated ∧
    art18NationalityCommencement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18NationalityCommencement.reading.source.provision.article.base,
        art18NationalityCommencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(18, "1")] := rfl

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityCommencement
