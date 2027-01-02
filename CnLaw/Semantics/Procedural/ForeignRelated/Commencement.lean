import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国涉外民事关系法律适用法》第五十二条：施行日期

现行《中华人民共和国涉外民事关系法律适用法》（`cn_03_022`，2010-10-28 通过，2011-04-01 施行）第五十二条：

本法自2011年4月1日起施行。

本模块核验第52条：施行日期有效且为 2011 年 4 月 1 日（`Ymd` 精确核对 `valid ∧ year = 2011 ∧ month = 4 ∧ day = 1`）∧ 本法自该日起施行 → 第52条要求成立。
日期之外的具体施行效果，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.ForeignRelated.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 第52条法定施行日期：有效公历日期且为 2011-04-01。 -/
@[legal_auxiliary "核对第52条法定施行日期 2011-04-01 的精确 Ymd 条件"]
def isCommencementDate (d : Ymd) : Bool :=
  d.valid && d.year == 2011 && d.month == 4 && d.day == 1

@[legal_model] structure CommencementFacts where
  /-- 施行日期。 -/
  effectiveDate : Ymd
  /-- 本法自该日期起施行。 -/
  lawTakesEffectOnDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art52Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_022", "2010-10-28"⟩ 52 "1"
       "本法自2011年4月1日起施行。"
     methods := [.literal]
     conclusion := "施行日期有效且为 2011-04-01 ∧ 本法自该日起施行的，第52条要求成立；日期无效、不符或未施行的不成立。"
     scopeNote := "只核第52条：施行日期以精确 Ymd 表达并核对 valid ∧ year=2011 ∧ month=4 ∧ day=1；具体施行效果由外部事实或有权解释核定。"
     externalFacts := ["施行日期是否为有效的 2011 年 4 月 1 日，本法是否自该日起施行。"] },
   fun f =>
     (FactStatus.ofBool (isCommencementDate f.effectiveDate)).and
       f.lawTakesEffectOnDate⟩

theorem art52_commencement_iff (f : CommencementFacts) :
    art52Commencement.expected f = .established ↔
      (isCommencementDate f.effectiveDate = true ∧
        f.lawTakesEffectOnDate = .established) := by
  unfold art52Commencement
  cases h : isCommencementDate f.effectiveDate <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art52_commencement_negated_iff (f : CommencementFacts) :
    art52Commencement.expected f = .negated ↔
      (isCommencementDate f.effectiveDate = false ∨
        f.lawTakesEffectOnDate = .negated) := by
  unfold art52Commencement
  cases h : isCommencementDate f.effectiveDate <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art52_commencement_edges :
    art52Commencement.expected ⟨⟨2011, 4, 1⟩, .established⟩ = .established ∧
    art52Commencement.expected ⟨⟨2011, 4, 2⟩, .established⟩ = .negated ∧
    art52Commencement.expected ⟨⟨2011, 4, 31⟩, .established⟩ = .negated ∧
    art52Commencement.expected ⟨⟨2012, 4, 1⟩, .established⟩ = .negated ∧
    art52Commencement.expected ⟨⟨2011, 4, 1⟩, .negated⟩ = .negated ∧
    art52Commencement.expected ⟨⟨2011, 4, 1⟩, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art52Commencement.reading.source.provision.article.base,
        art52Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(52, "1")] := rfl

end CnLaw.Semantics.Procedural.ForeignRelated.Commencement
