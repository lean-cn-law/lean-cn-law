import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第二十九条：施行日期

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第二十九条：

本条例自公布之日起施行。

本模块核验第29条：施行日期为公布之日（1990-10-30）∧ 本条例自公布之日起施行 → 第29条要求成立。
日期与施行的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "公布日期：1990-10-30，依据本条例源数据 edition 与 effective 字段。"]
def isPromulgationDate (d : Ymd) : Bool :=
  d.valid && d.year == 1990 && d.month == 10 && d.day == 30

@[legal_model] structure CommencementFacts where
  /-- 施行日期（应为公布之日）。 -/
  effectiveDate : Ymd
  /-- 本条例自公布之日起施行。 -/
  lawTakesEffectOnPromulgationDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_019", "1990-10-30"⟩ 29 "1"
       "本条例自公布之日起施行。"
     methods := [.literal]
     conclusion := "施行日期为公布之日（1990-10-30）∧ 本条例自公布之日起施行的，第29条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第29条：公布日期与施行事实的认定由外部事实或有权解释核定；公布日期按本条例源数据 edition/effective 字段。"
     externalFacts := ["施行日期是否为1990-10-30，本条例是否自公布之日起施行。"] },
   fun f =>
     (FactStatus.ofBool (isPromulgationDate f.effectiveDate)).and
       f.lawTakesEffectOnPromulgationDate⟩

theorem art29_commencement_iff (f : CommencementFacts) :
    art29Commencement.expected f = .established ↔
      (isPromulgationDate f.effectiveDate = true ∧
        f.lawTakesEffectOnPromulgationDate = .established) := by
  unfold art29Commencement
  cases h : isPromulgationDate f.effectiveDate <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art29_commencement_negated_iff (f : CommencementFacts) :
    art29Commencement.expected f = .negated ↔
      (isPromulgationDate f.effectiveDate = false ∨
        f.lawTakesEffectOnPromulgationDate = .negated) := by
  unfold art29Commencement
  cases h : isPromulgationDate f.effectiveDate <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art29_commencement_edges :
    art29Commencement.expected ⟨⟨1990, 10, 30⟩, .established⟩ = .established ∧
    art29Commencement.expected ⟨⟨1990, 10, 29⟩, .established⟩ = .negated ∧
    art29Commencement.expected ⟨⟨1990, 10, 30⟩, .negated⟩ = .negated ∧
    art29Commencement.expected ⟨⟨1991, 1, 1⟩, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art29Commencement.reading.source.provision.article.base,
        art29Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(29, "1")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.Commencement
