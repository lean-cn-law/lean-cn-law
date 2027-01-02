import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第三十九条：施行日期

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行，文本保留原施行日期条款）第三十九条：

本法自1989年8月1日起施行。

本模块核验第39条：施行日期为1989-08-01 ∧ 本法自1989年8月1日起施行 → 第39条要求成立。
日期与施行的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "施行日期：1989-08-01，依据第三十九条原文；合并版元数据 edition/effective 为2021-04-29（修正并施行），第三十九条保留原施行日期。"]
def isDesignatedEffectiveDate (d : Ymd) : Bool :=
  d.valid && d.year == 1989 && d.month == 8 && d.day == 1

@[legal_model] structure CommencementFacts where
  /-- 施行日期（按第三十九条原文应为1989-08-01）。 -/
  effectiveDate : Ymd
  /-- 本法自1989年8月1日起施行。 -/
  lawTakesEffectOnDesignatedDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39Commencement :
    LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 39 "1"
       "本法自1989年8月1日起施行。"
     methods := [.literal]
     conclusion := "施行日期为1989-08-01 ∧ 本法自1989年8月1日起施行的，第39条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第39条：施行日期与施行事实的认定由外部事实或有权解释核定；施行日期按条文原文（1989-08-01），本模块采用合并版源身份 cn_05_008/2021-04-29。"
     externalFacts := ["施行日期是否为1989-08-01，本法是否自1989年8月1日起施行。"] },
   fun f =>
     (FactStatus.ofBool (isDesignatedEffectiveDate f.effectiveDate)).and
       f.lawTakesEffectOnDesignatedDate⟩

theorem art39_commencement_iff (f : CommencementFacts) :
    art39Commencement.expected f = .established ↔
      (isDesignatedEffectiveDate f.effectiveDate = true ∧
        f.lawTakesEffectOnDesignatedDate = .established) := by
  unfold art39Commencement
  cases h : isDesignatedEffectiveDate f.effectiveDate <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art39_commencement_negated_iff (f : CommencementFacts) :
    art39Commencement.expected f = .negated ↔
      (isDesignatedEffectiveDate f.effectiveDate = false ∨
        f.lawTakesEffectOnDesignatedDate = .negated) := by
  unfold art39Commencement
  cases h : isDesignatedEffectiveDate f.effectiveDate <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art39_commencement_edges :
    art39Commencement.expected ⟨⟨1989, 8, 1⟩, .established⟩ = .established ∧
    art39Commencement.expected ⟨⟨1989, 7, 31⟩, .established⟩ = .negated ∧
    art39Commencement.expected ⟨⟨1989, 8, 1⟩, .negated⟩ = .negated ∧
    art39Commencement.expected ⟨⟨2021, 4, 29⟩, .established⟩ = .negated ∧
    art39Commencement.expected ⟨⟨1990, 8, 1⟩, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art39Commencement.reading.source.provision.article.base,
        art39Commencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(39, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.Commencement
