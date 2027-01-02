import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第三十条：施行日期

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第三十条：

本法自2018年5月1日起施行。

本模块核验第30条：施行日期为2018-05-01 ∧ 本法自2018年5月1日起施行 → 第30条要求成立。
日期与施行的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "施行日期：2018-05-01，依据第三十条原文及源数据 effective 字段。"]
def isEffectiveDate (d : Ymd) : Bool :=
  d.valid && d.year == 2018 && d.month == 5 && d.day == 1

@[legal_model] structure CommencementFacts where
  /-- 施行日期（应为2018-05-01）。 -/
  effectiveDate : Ymd
  /-- 本法自2018年5月1日起施行。 -/
  lawTakesEffectOnDesignatedDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 30 "1"
       "本法自2018年5月1日起施行。"
     methods := [.literal]
     conclusion := "施行日期为2018-05-01 ∧ 本法自2018年5月1日起施行的，第30条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第30条：施行日期与施行事实的认定由外部事实或有权解释核定；施行日期按第三十条原文及源数据 effective 字段（2018-05-01）。"
     externalFacts := ["施行日期是否为2018-05-01，本法是否自2018年5月1日起施行。"] },
   fun f =>
     (FactStatus.ofBool (isEffectiveDate f.effectiveDate)).and
       f.lawTakesEffectOnDesignatedDate⟩

theorem art30_commencement_iff (f : CommencementFacts) :
    art30Commencement.expected f = .established ↔
      (isEffectiveDate f.effectiveDate = true ∧
        f.lawTakesEffectOnDesignatedDate = .established) := by
  unfold art30Commencement
  cases h : isEffectiveDate f.effectiveDate <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art30_commencement_negated_iff (f : CommencementFacts) :
    art30Commencement.expected f = .negated ↔
      (isEffectiveDate f.effectiveDate = false ∨
        f.lawTakesEffectOnDesignatedDate = .negated) := by
  unfold art30Commencement
  cases h : isEffectiveDate f.effectiveDate <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art30_commencement_edges :
    art30Commencement.expected ⟨⟨2018, 5, 1⟩, .established⟩ = .established ∧
    art30Commencement.expected ⟨⟨2018, 4, 30⟩, .established⟩ = .negated ∧
    art30Commencement.expected ⟨⟨2018, 5, 2⟩, .established⟩ = .negated ∧
    art30Commencement.expected ⟨⟨2019, 5, 1⟩, .established⟩ = .negated ∧
    art30Commencement.expected ⟨⟨2018, 4, 27⟩, .established⟩ = .negated ∧
    art30Commencement.expected ⟨⟨2018, 5, 1⟩, .negated⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art30Commencement.reading.source.provision.article.base,
        art30Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(30, "1")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.Commencement
