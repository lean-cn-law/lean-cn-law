import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百二十二条：施行日期

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百二十二条：

本法自2023年1月1日起施行。

本模块核验第122条：本法自2023年1月1日起施行的，第122条要求成立。
施行日期的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.Commencement

open CnLaw CnLaw.Organization

@[legal_model] structure CommencementFacts where
  /-- 本法自2023年1月1日起施行。 -/
  lawTakesEffectOn2023Jan1 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art122Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 122 "1"
       "本法自2023年1月1日起施行。"
     methods := [.literal]
     conclusion := "本法自2023年1月1日起施行的，第122条要求成立；否则不成立。"
     scopeNote := "只核第122条施行日期要件；日期效力由外部事实或有权解释核定。"
     externalFacts := ["本法是否自2023年1月1日起施行。"] },
   fun f => f.lawTakesEffectOn2023Jan1⟩

theorem art122_commencement_iff (f : CommencementFacts) :
    art122Commencement.expected f = .established ↔
      f.lawTakesEffectOn2023Jan1 = .established := by
  unfold art122Commencement
  rfl

theorem art122_commencement_negated_iff (f : CommencementFacts) :
    art122Commencement.expected f = .negated ↔
      f.lawTakesEffectOn2023Jan1 = .negated := by
  unfold art122Commencement
  rfl

theorem art122_commencement_edges :
    art122Commencement.expected ⟨.established⟩ = .established ∧
    art122Commencement.expected ⟨.negated⟩ = .negated ∧
    art122Commencement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art122Commencement.reading.source.provision.article.base,
        art122Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(122, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.Commencement
