import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第三十六条：施行日期

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正，文本保留原施行日期条款）第三十六条：

本法自2005年4月1日起施行。

本模块核验第36条：施行日期为2005-04-01 ∧ 本法自2005年4月1日起施行 → 第36条要求成立。
日期与施行的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "施行日期：2005-04-01，依据第三十六条原文；合并版元数据 edition/effective 为2019-04-23（修正），第三十六条保留原施行日期。"]
def isDesignatedEffectiveDate (d : Ymd) : Bool :=
  d.valid && d.year == 2005 && d.month == 4 && d.day == 1

@[legal_model] structure CommencementFacts where
  /-- 施行日期（按第三十六条原文应为2005-04-01）。 -/
  effectiveDate : Ymd
  /-- 本法自2005年4月1日起施行。 -/
  lawTakesEffectOnDesignatedDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 36 "1"
       "本法自2005年4月1日起施行。"
     methods := [.literal]
     conclusion := "施行日期为2005-04-01 ∧ 本法自2005年4月1日起施行的，第36条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第36条：施行日期与施行事实的认定由外部事实或有权解释核定；施行日期按条文原文（2005-04-01），本模块采用合并版源身份 cn_03_019/2019-04-23。"
     externalFacts := ["施行日期是否为2005-04-01，本法是否自2005年4月1日起施行。"] },
   fun f =>
     (FactStatus.ofBool (isDesignatedEffectiveDate f.effectiveDate)).and
       f.lawTakesEffectOnDesignatedDate⟩

theorem art36_commencement_iff (f : CommencementFacts) :
    art36Commencement.expected f = .established ↔
      (isDesignatedEffectiveDate f.effectiveDate = true ∧
        f.lawTakesEffectOnDesignatedDate = .established) := by
  unfold art36Commencement
  cases h : isDesignatedEffectiveDate f.effectiveDate <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art36_commencement_negated_iff (f : CommencementFacts) :
    art36Commencement.expected f = .negated ↔
      (isDesignatedEffectiveDate f.effectiveDate = false ∨
        f.lawTakesEffectOnDesignatedDate = .negated) := by
  unfold art36Commencement
  cases h : isDesignatedEffectiveDate f.effectiveDate <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art36_commencement_edges :
    art36Commencement.expected ⟨⟨2005, 4, 1⟩, .established⟩ = .established ∧
    art36Commencement.expected ⟨⟨2005, 3, 31⟩, .established⟩ = .negated ∧
    art36Commencement.expected ⟨⟨2005, 4, 2⟩, .established⟩ = .negated ∧
    art36Commencement.expected ⟨⟨2006, 4, 1⟩, .established⟩ = .negated ∧
    art36Commencement.expected ⟨⟨2019, 4, 23⟩, .established⟩ = .negated ∧
    art36Commencement.expected ⟨⟨2005, 4, 1⟩, .negated⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art36Commencement.reading.source.provision.article.base,
        art36Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(36, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.Commencement
