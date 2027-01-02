import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国非物质文化遗产法》第四十五条：施行日期

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第四十五条：

本法自2011年6月1日起施行。

本模块核验第45条：施行日期有效且为 2011 年 6 月 1 日（`Ymd` 精确核对 `valid ∧ year = 2011 ∧ month = 6 ∧ day = 1`）∧ 本法自该日起施行 → 第45条要求成立。
日期之外的具体施行效果，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 第45条法定施行日期：有效公历日期且为 2011-06-01。 -/
@[legal_auxiliary "核对第45条法定施行日期 2011-06-01 的精确 Ymd 条件"]
def isCommencementDate (d : Ymd) : Bool :=
  d.valid && d.year == 2011 && d.month == 6 && d.day == 1

@[legal_model] structure CommencementFacts where
  /-- 施行日期。 -/
  effectiveDate : Ymd
  /-- 本法自该日期起施行。 -/
  lawTakesEffectOnDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 45 "1"
       "本法自2011年6月1日起施行。"
     methods := [.literal]
     conclusion := "施行日期有效且为 2011-06-01 ∧ 本法自该日起施行的，第45条要求成立；日期无效、不符或未施行的不成立。"
     scopeNote := "只核第45条：施行日期以精确 Ymd 表达并核对 valid ∧ year=2011 ∧ month=6 ∧ day=1；具体施行效果由外部事实或有权解释核定。"
     externalFacts := ["施行日期是否为有效的 2011 年 6 月 1 日，本法是否自该日起施行。"] },
   fun f =>
     (FactStatus.ofBool (isCommencementDate f.effectiveDate)).and
       f.lawTakesEffectOnDate⟩

theorem art45_commencement_iff (f : CommencementFacts) :
    art45Commencement.expected f = .established ↔
      (isCommencementDate f.effectiveDate = true ∧
        f.lawTakesEffectOnDate = .established) := by
  unfold art45Commencement
  cases h : isCommencementDate f.effectiveDate <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art45_commencement_negated_iff (f : CommencementFacts) :
    art45Commencement.expected f = .negated ↔
      (isCommencementDate f.effectiveDate = false ∨
        f.lawTakesEffectOnDate = .negated) := by
  unfold art45Commencement
  cases h : isCommencementDate f.effectiveDate <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art45_commencement_edges :
    art45Commencement.expected ⟨⟨2011, 6, 1⟩, .established⟩ = .established ∧
    art45Commencement.expected ⟨⟨2011, 6, 2⟩, .established⟩ = .negated ∧
    art45Commencement.expected ⟨⟨2011, 5, 31⟩, .established⟩ = .negated ∧
    art45Commencement.expected ⟨⟨2012, 6, 1⟩, .established⟩ = .negated ∧
    art45Commencement.expected ⟨⟨2011, 6, 1⟩, .negated⟩ = .negated ∧
    art45Commencement.expected ⟨⟨2011, 6, 1⟩, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art45Commencement.reading.source.provision.article.base,
        art45Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(45, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.Commencement
