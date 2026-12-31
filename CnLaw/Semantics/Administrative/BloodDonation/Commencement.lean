import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国献血法》第二十四条：施行日期

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第二十四条：

本法自1998年10月1日起施行。

本模块核验第24条：施行日期有效且为 1998 年 10 月 1 日（`Ymd` 精确核对 `valid ∧ year = 1998 ∧ month = 10 ∧ day = 1`）∧ 本法自该日起施行 → 第24条要求成立。
日期之外的具体施行效果，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 第24条法定施行日期：有效公历日期且为 1998-10-01。 -/
@[legal_auxiliary "核对第24条法定施行日期 1998-10-01 的精确 Ymd 条件"]
def isCommencementDate (d : Ymd) : Bool :=
  d.valid && d.year == 1998 && d.month == 10 && d.day == 1

@[legal_model] structure CommencementFacts where
  /-- 施行日期。 -/
  effectiveDate : Ymd
  /-- 本法自该日期起施行。 -/
  lawTakesEffectOnDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 24 "1"
       "本法自1998年10月1日起施行。"
     methods := [.literal]
     conclusion := "施行日期有效且为 1998-10-01 ∧ 本法自该日起施行的，第24条要求成立；日期无效、不符或未施行的不成立。"
     scopeNote := "只核第24条：施行日期以精确 Ymd 表达并核对 valid ∧ year=1998 ∧ month=10 ∧ day=1；具体施行效果由外部事实或有权解释核定。"
     externalFacts := ["施行日期是否为有效的 1998 年 10 月 1 日，本法是否自该日起施行。"] },
   fun f =>
     (FactStatus.ofBool (isCommencementDate f.effectiveDate)).and
       f.lawTakesEffectOnDate⟩

theorem art24_commencement_iff (f : CommencementFacts) :
    art24Commencement.expected f = .established ↔
      (isCommencementDate f.effectiveDate = true ∧
        f.lawTakesEffectOnDate = .established) := by
  unfold art24Commencement
  cases h : isCommencementDate f.effectiveDate <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art24_commencement_negated_iff (f : CommencementFacts) :
    art24Commencement.expected f = .negated ↔
      (isCommencementDate f.effectiveDate = false ∨
        f.lawTakesEffectOnDate = .negated) := by
  unfold art24Commencement
  cases h : isCommencementDate f.effectiveDate <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art24_commencement_edges :
    art24Commencement.expected ⟨⟨1998, 10, 1⟩, .established⟩ = .established ∧
    art24Commencement.expected ⟨⟨1998, 10, 2⟩, .established⟩ = .negated ∧
    art24Commencement.expected ⟨⟨1998, 9, 30⟩, .established⟩ = .negated ∧
    art24Commencement.expected ⟨⟨1999, 10, 1⟩, .established⟩ = .negated ∧
    art24Commencement.expected ⟨⟨1998, 10, 1⟩, .negated⟩ = .negated ∧
    art24Commencement.expected ⟨⟨1998, 10, 1⟩, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24Commencement.reading.source.provision.article.base,
        art24Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(24, "1")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.Commencement
