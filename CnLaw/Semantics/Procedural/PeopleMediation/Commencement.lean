import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第三十五条：施行日期

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第三十五条：

本法自2011年1月1日起施行。

本模块核验第35条：施行日期为2011-01-01 ∧ 本法自2011-01-01起施行 → 第35条要求成立。
日期与施行的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "施行日期：2011-01-01，依据本条例源数据 effective 字段及第三十五条原文。"]
def isEffectiveDate (d : Ymd) : Bool :=
  d.valid && d.year == 2011 && d.month == 1 && d.day == 1

@[legal_model] structure CommencementFacts where
  /-- 施行日期（应为2011-01-01）。 -/
  effectiveDate : Ymd
  /-- 本法自2011年1月1日起施行。 -/
  lawTakesEffectOnDesignatedDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 35 "1"
       "本法自2011年1月1日起施行。"
     methods := [.literal]
     conclusion := "施行日期为2011-01-01 ∧ 本法自2011年1月1日起施行的，第35条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第35条：施行日期与施行事实的认定由外部事实或有权解释核定；施行日期按条文原文与源数据 effective 字段（2011-01-01）。"
     externalFacts := ["施行日期是否为2011-01-01，本法是否自2011年1月1日起施行。"] },
   fun f =>
     (FactStatus.ofBool (isEffectiveDate f.effectiveDate)).and
       f.lawTakesEffectOnDesignatedDate⟩

theorem art35_commencement_iff (f : CommencementFacts) :
    art35Commencement.expected f = .established ↔
      (isEffectiveDate f.effectiveDate = true ∧
        f.lawTakesEffectOnDesignatedDate = .established) := by
  unfold art35Commencement
  cases h : isEffectiveDate f.effectiveDate <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art35_commencement_negated_iff (f : CommencementFacts) :
    art35Commencement.expected f = .negated ↔
      (isEffectiveDate f.effectiveDate = false ∨
        f.lawTakesEffectOnDesignatedDate = .negated) := by
  unfold art35Commencement
  cases h : isEffectiveDate f.effectiveDate <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art35_commencement_edges :
    art35Commencement.expected ⟨⟨2011, 1, 1⟩, .established⟩ = .established ∧
    art35Commencement.expected ⟨⟨2010, 12, 31⟩, .established⟩ = .negated ∧
    art35Commencement.expected ⟨⟨2011, 1, 1⟩, .negated⟩ = .negated ∧
    art35Commencement.expected ⟨⟨2011, 1, 2⟩, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art35Commencement.reading.source.provision.article.base,
        art35Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(35, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.Commencement
