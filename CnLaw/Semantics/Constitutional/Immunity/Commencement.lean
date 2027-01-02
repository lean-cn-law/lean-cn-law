import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第二十三条：施行日期

现行《中华人民共和国外国国家豁免法》（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）第二十三条：

本法自2024年1月1日起施行。

本模块核验第23条：本法自2024年1月1日起施行的，第23条要求成立。
施行日期的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.Commencement

open CnLaw CnLaw.Organization

@[legal_model] structure CommencementFacts where
  /-- 本法自2024年1月1日起施行。 -/
  lawTakesEffectOn2024Jan1 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2023-09-01"⟩ 23 "1"
       "本法自2024年1月1日起施行。"
     methods := [.literal]
     conclusion := "本法自2024年1月1日起施行的，第23条要求成立；否则不成立。"
     scopeNote := "只核第23条施行日期要件；日期效力由外部事实或有权解释核定。"
     externalFacts := ["本法是否自2024年1月1日起施行。"] },
   fun f => f.lawTakesEffectOn2024Jan1⟩

theorem art23_commencement_iff (f : CommencementFacts) :
    art23Commencement.expected f = .established ↔
      f.lawTakesEffectOn2024Jan1 = .established := by
  unfold art23Commencement
  rfl

theorem art23_commencement_negated_iff (f : CommencementFacts) :
    art23Commencement.expected f = .negated ↔
      f.lawTakesEffectOn2024Jan1 = .negated := by
  unfold art23Commencement
  rfl

theorem art23_commencement_edges :
    art23Commencement.expected ⟨.established⟩ = .established ∧
    art23Commencement.expected ⟨.negated⟩ = .negated ∧
    art23Commencement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art23Commencement.reading.source.provision.article.base,
        art23Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(23, "1")] := rfl

end CnLaw.Semantics.Constitutional.Immunity.Commencement
