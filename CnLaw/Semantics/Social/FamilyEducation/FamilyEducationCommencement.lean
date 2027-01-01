import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第五十五条：施行日期

现行《中华人民共和国家庭教育促进法》（`cn_06_028`，2021-10-23 通过，2022-01-01 施行）第五十五条：

本法自2022年1月1日起施行。

本模块核验第55条：本法自2022年1月1日起施行的，第55条要求成立。
施行日期的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.FamilyEducationCommencement

open CnLaw CnLaw.Organization

@[legal_model] structure FamilyEducationCommencementFacts where
  /-- 本法自2022年1月1日起施行。 -/
  lawTakesEffectOn2022Jan1 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55FamilyEducationCommencement :
    LegalModel (FamilyEducationCommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_028", "2022-01-01"⟩ 55 "1"
       "本法自2022年1月1日起施行。"
     methods := [.literal]
     conclusion := "本法自2022年1月1日起施行的，第55条要求成立；否则不成立。"
     scopeNote := "只核第55条施行日期要件；日期效力由外部事实或有权解释核定。"
     externalFacts := ["本法是否自2022年1月1日起施行。"] },
   fun f => f.lawTakesEffectOn2022Jan1⟩

theorem art55_family_education_commencement_iff (f : FamilyEducationCommencementFacts) :
    art55FamilyEducationCommencement.expected f = .established ↔
      f.lawTakesEffectOn2022Jan1 = .established := by
  unfold art55FamilyEducationCommencement
  rfl

theorem art55_family_education_commencement_negated_iff (f : FamilyEducationCommencementFacts) :
    art55FamilyEducationCommencement.expected f = .negated ↔
      f.lawTakesEffectOn2022Jan1 = .negated := by
  unfold art55FamilyEducationCommencement
  rfl

theorem art55_family_education_commencement_edges :
    art55FamilyEducationCommencement.expected ⟨.established⟩ = .established ∧
    art55FamilyEducationCommencement.expected ⟨.negated⟩ = .negated ∧
    art55FamilyEducationCommencement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art55FamilyEducationCommencement.reading.source.provision.article.base,
        art55FamilyEducationCommencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(55, "1")] := rfl

end CnLaw.Semantics.Social.FamilyEducation.FamilyEducationCommencement
