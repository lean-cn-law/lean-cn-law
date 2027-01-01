import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公证法》第四十七条：施行日期

现行《中华人民共和国公证法》（`cn_04_047`，2017-09-01 修正，2018-01-01 施行）第四十七条：

本法自2006年3月1日起施行。

本模块核验第47条：本法自2006年3月1日起施行的，第47条要求成立。
施行日期的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement

open CnLaw CnLaw.Organization

@[legal_model] structure NotarizationCommencementFacts where
  /-- 本法自2006年3月1日起施行。 -/
  lawTakesEffectOn2006Mar1 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47NotarizationCommencement :
    LegalModel (NotarizationCommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 47 "1"
       "本法自2006年3月1日起施行。"
     methods := [.literal]
     conclusion := "本法自2006年3月1日起施行的，第47条要求成立；否则不成立。"
     scopeNote := "只核第47条施行日期要件；日期效力由外部事实或有权解释核定。"
     externalFacts := ["本法是否自2006年3月1日起施行。"] },
   fun f => f.lawTakesEffectOn2006Mar1⟩

theorem art47_notarization_commencement_iff (f : NotarizationCommencementFacts) :
    art47NotarizationCommencement.expected f = .established ↔
      f.lawTakesEffectOn2006Mar1 = .established := by
  unfold art47NotarizationCommencement
  rfl

theorem art47_notarization_commencement_negated_iff (f : NotarizationCommencementFacts) :
    art47NotarizationCommencement.expected f = .negated ↔
      f.lawTakesEffectOn2006Mar1 = .negated := by
  unfold art47NotarizationCommencement
  rfl

theorem art47_notarization_commencement_edges :
    art47NotarizationCommencement.expected ⟨.established⟩ = .established ∧
    art47NotarizationCommencement.expected ⟨.negated⟩ = .negated ∧
    art47NotarizationCommencement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art47NotarizationCommencement.reading.source.provision.article.base,
        art47NotarizationCommencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(47, "1")] := rfl

end CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement
