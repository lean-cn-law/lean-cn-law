import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国黑土地保护法》第三十八条：施行日期

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第三十八条：

本法自2022年8月1日起施行。

本模块采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期核验第38条施行日期边界：达到 2022-08-01（含当日）的合法公历日期为已施行；在此之前为未施行；非法公历日期失败关闭为未定。
本模块不认定立法缺陷；时效起点和个案适用由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.Commencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure Art38Facts where
  /-- 待核验的公历日期。 -/
  effectiveDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art38 :
    LegalModel (Art38Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 38 "1"
       "本法自2022年8月1日起施行。"
     methods := [.literal]
     conclusion := "合法公历日期达到2022-08-01（含当日）的，第38条施行事实成立；早于该日为未施行；非法日期为未定。"
     scopeNote := "只核第38条施行日期界限：公历日期合法性、施行起点及个案适用由外部事实或有权解释核定。"
     externalFacts := ["待核验公历日期是否合法且是否达到2022-08-01"] },
   fun f =>
     if !f.effectiveDate.valid then .undetermined
     else FactStatus.ofBool (({ year := 2022, month := 8, day := 1 } : Ymd).le f.effectiveDate)⟩

theorem art38_iff (f : Art38Facts) :
    art38.expected f = .established ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2022, month := 8, day := 1 } : Ymd).le f.effectiveDate = true := by
  rcases f with ⟨d⟩
  unfold art38
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_established_iff, hv]

theorem art38_negated_iff (f : Art38Facts) :
    art38.expected f = .negated ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2022, month := 8, day := 1 } : Ymd).le f.effectiveDate = false := by
  rcases f with ⟨d⟩
  unfold art38
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_negated_iff, hv]

theorem art38_edges :
    art38.expected ⟨{ year := 2022, month := 7, day := 31 }⟩ = .negated ∧
    art38.expected ⟨{ year := 2022, month := 8, day := 1 }⟩ = .established ∧
    art38.expected ⟨{ year := 2022, month := 8, day := 2 }⟩ = .established ∧
    art38.expected ⟨{ year := 2022, month := 6, day := 24 }⟩ = .negated ∧
    art38.expected ⟨{ year := 2022, month := 12, day := 31 }⟩ = .established ∧
    art38.expected ⟨{ year := 2023, month := 8, day := 1 }⟩ = .established ∧
    art38.expected ⟨{ year := 2022, month := 13, day := 1 }⟩ = .undetermined ∧
    art38.expected ⟨{ year := 2022, month := 2, day := 29 }⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art38.reading.source.provision.article.base,
      art38.reading.source.provision.paragraph) = (38, "1") := rfl

end CnLaw.Semantics.BlackSoil.Commencement
