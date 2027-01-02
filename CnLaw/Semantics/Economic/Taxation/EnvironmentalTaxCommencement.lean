import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国环境保护税法》第二十九条：施行日期

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行，合并版条文保留原施行日期条款）第二十九条：

本法自2018年1月1日起施行。

本模块采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期核验第29条施行日期边界：达到 2018-01-01（含当日）的合法公历日期为已施行；在此之前为未施行；非法公历日期失败关闭为未定。2025-10-28 第二次修正版施行不改变本条原施行日文字。
本模块不认定立法缺陷；时效起点和个案适用由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCommencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure Art29Facts where
  /-- 待核验的公历日期。 -/
  effectiveDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art29 :
    LegalModel (Art29Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 29 "1"
       "本法自2018年1月1日起施行。"
     methods := [.literal]
     conclusion := "合法公历日期达到2018-01-01（含当日）的，第29条施行事实成立；早于该日为未施行；非法日期为未定。"
     scopeNote := "只核第29条施行日期界限：公历日期合法性、施行起点及2025-10-28修正版的衔接与个案适用由外部事实或有权解释核定。"
     externalFacts := ["待核验公历日期是否合法且是否达到2018-01-01"] },
   fun f =>
     if !f.effectiveDate.valid then .undetermined
     else FactStatus.ofBool (({ year := 2018, month := 1, day := 1 } : Ymd).le f.effectiveDate)⟩

theorem art29_iff (f : Art29Facts) :
    art29.expected f = .established ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2018, month := 1, day := 1 } : Ymd).le f.effectiveDate = true := by
  rcases f with ⟨d⟩
  unfold art29
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_established_iff, hv]

theorem art29_negated_iff (f : Art29Facts) :
    art29.expected f = .negated ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2018, month := 1, day := 1 } : Ymd).le f.effectiveDate = false := by
  rcases f with ⟨d⟩
  unfold art29
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_negated_iff, hv]

theorem art29_edges :
    art29.expected ⟨{ year := 2017, month := 12, day := 31 }⟩ = .negated ∧
    art29.expected ⟨{ year := 2018, month := 1, day := 1 }⟩ = .established ∧
    art29.expected ⟨{ year := 2018, month := 1, day := 2 }⟩ = .established ∧
    art29.expected ⟨{ year := 2017, month := 6, day := 1 }⟩ = .negated ∧
    art29.expected ⟨{ year := 2018, month := 12, day := 31 }⟩ = .established ∧
    art29.expected ⟨{ year := 2025, month := 10, day := 27 }⟩ = .established ∧
    art29.expected ⟨{ year := 2025, month := 10, day := 28 }⟩ = .established ∧
    art29.expected ⟨{ year := 2019, month := 1, day := 1 }⟩ = .established ∧
    art29.expected ⟨{ year := 2018, month := 13, day := 1 }⟩ = .undetermined ∧
    art29.expected ⟨{ year := 2017, month := 2, day := 29 }⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art29.reading.source.provision.article.base,
      art29.reading.source.provision.paragraph) = (29, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCommencement
