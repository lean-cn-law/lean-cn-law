import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国乡村振兴促进法》第七十四条：施行日期

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过并公布，2021-06-01 施行）第七十四条：

本法自2021年6月1日起施行。

本模块采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期核验第74条施行日期边界：达到 2021-06-01（含当日）的合法公历日期为已施行；在此之前为未施行；非法公历日期失败关闭为未定。
本模块不认定立法缺陷；时效起点和个案适用由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure Art74Facts where
  /-- 待核验的公历日期。 -/
  effectiveDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art74 :
    LegalModel (Art74Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 74 "1"
       "本法自2021年6月1日起施行。"
     methods := [.literal]
     conclusion := "合法公历日期达到2021-06-01（含当日）的，第74条施行事实成立；早于该日为未施行；非法日期为未定。"
     scopeNote := "只核第74条施行日期界限：公历日期合法性、施行起点及个案溯及适用由外部事实或有权解释核定。"
     externalFacts := ["待核验公历日期是否合法且是否达到2021-06-01"] },
   fun f =>
     if !f.effectiveDate.valid then .undetermined
     else FactStatus.ofBool (({ year := 2021, month := 6, day := 1 } : Ymd).le f.effectiveDate)⟩

theorem art74_iff (f : Art74Facts) :
    art74.expected f = .established ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2021, month := 6, day := 1 } : Ymd).le f.effectiveDate = true := by
  rcases f with ⟨d⟩
  unfold art74
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_established_iff, hv]

theorem art74_negated_iff (f : Art74Facts) :
    art74.expected f = .negated ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2021, month := 6, day := 1 } : Ymd).le f.effectiveDate = false := by
  rcases f with ⟨d⟩
  unfold art74
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_negated_iff, hv]

theorem art74_edges :
    art74.expected ⟨{ year := 2021, month := 5, day := 31 }⟩ = .negated ∧
    art74.expected ⟨{ year := 2021, month := 6, day := 1 }⟩ = .established ∧
    art74.expected ⟨{ year := 2021, month := 6, day := 2 }⟩ = .established ∧
    art74.expected ⟨{ year := 2021, month := 4, day := 29 }⟩ = .negated ∧
    art74.expected ⟨{ year := 2021, month := 1, day := 1 }⟩ = .negated ∧
    art74.expected ⟨{ year := 2021, month := 12, day := 31 }⟩ = .established ∧
    art74.expected ⟨{ year := 2022, month := 6, day := 1 }⟩ = .established ∧
    art74.expected ⟨{ year := 2021, month := 13, day := 1 }⟩ = .undetermined ∧
    art74.expected ⟨{ year := 2021, month := 2, day := 29 }⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art74.reading.source.provision.article.base,
      art74.reading.source.provision.paragraph) = (74, "1") := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.Commencement
