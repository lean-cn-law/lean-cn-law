import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国红十字会法》第三十条：施行日期

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第三十条：

本法自2017年5月8日起施行。

本模块核验第30条：施行日期有效且为 2017 年 5 月 8 日（`Ymd` 精确核对 `valid ∧ year = 2017 ∧ month = 5 ∧ day = 8`）∧ 本法自该日起施行 → 第30条要求成立。
日期之外的具体施行效果，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 第30条法定施行日期：有效公历日期且为 2017-05-08。 -/
@[legal_auxiliary "核对第30条法定施行日期 2017-05-08 的精确 Ymd 条件"]
def isCommencementDate (d : Ymd) : Bool :=
  d.valid && d.year == 2017 && d.month == 5 && d.day == 8

@[legal_model] structure CommencementFacts where
  /-- 施行日期。 -/
  effectiveDate : Ymd
  /-- 本法自该日期起施行。 -/
  lawTakesEffectOnDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 30 "1"
       "本法自2017年5月8日起施行。"
     methods := [.literal]
     conclusion := "施行日期有效且为 2017-05-08 ∧ 本法自该日起施行的，第30条要求成立；日期无效、不符或未施行的不成立。"
     scopeNote := "只核第30条：施行日期以精确 Ymd 表达并核对 valid ∧ year=2017 ∧ month=5 ∧ day=8；具体施行效果由外部事实或有权解释核定。"
     externalFacts := ["施行日期是否为有效的 2017 年 5 月 8 日，本法是否自该日起施行。"] },
   fun f =>
     (FactStatus.ofBool (isCommencementDate f.effectiveDate)).and
       f.lawTakesEffectOnDate⟩

theorem art30_commencement_iff (f : CommencementFacts) :
    art30Commencement.expected f = .established ↔
      (isCommencementDate f.effectiveDate = true ∧
        f.lawTakesEffectOnDate = .established) := by
  unfold art30Commencement
  cases h : isCommencementDate f.effectiveDate <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art30_commencement_negated_iff (f : CommencementFacts) :
    art30Commencement.expected f = .negated ↔
      (isCommencementDate f.effectiveDate = false ∨
        f.lawTakesEffectOnDate = .negated) := by
  unfold art30Commencement
  cases h : isCommencementDate f.effectiveDate <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art30_commencement_edges :
    art30Commencement.expected ⟨⟨2017, 5, 8⟩, .established⟩ = .established ∧
    art30Commencement.expected ⟨⟨2017, 5, 9⟩, .established⟩ = .negated ∧
    art30Commencement.expected ⟨⟨2017, 5, 7⟩, .established⟩ = .negated ∧
    art30Commencement.expected ⟨⟨2018, 5, 8⟩, .established⟩ = .negated ∧
    art30Commencement.expected ⟨⟨2017, 5, 8⟩, .negated⟩ = .negated ∧
    art30Commencement.expected ⟨⟨2017, 5, 8⟩, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art30Commencement.reading.source.provision.article.base,
        art30Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(30, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.Commencement
