import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国专利法》第八十二条：施行日期

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行；合并版条文保留原施行日期条款）第八十二条：

本法自1985年4月1日起施行。

本模块采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期核验第82条施行日期边界：达到 1985-04-01（含当日）的合法公历日期为已施行；在此之前为未施行；非法公历日期失败关闭为未定。2020-10-17 修正版自 2021-06-01 施行不改变本条原施行日文字。
本模块不认定立法缺陷；时效起点和个案适用由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCommencement

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure Art82Facts where
  /-- 待核验的公历日期。 -/
  effectiveDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art82 :
    LegalModel (Art82Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 82 "1"
       "本法自1985年4月1日起施行。"
     methods := [.literal]
     conclusion := "合法公历日期达到1985-04-01（含当日）的，第82条施行事实成立；早于该日为未施行；非法日期为未定。"
     scopeNote := "只核第82条施行日期界限：公历日期合法性、施行起点及2020-10-17修正版（2021-06-01施行）的衔接与个案适用由外部事实或有权解释核定。"
     externalFacts := ["待核验公历日期是否合法且是否达到1985-04-01"] },
   fun f =>
     if !f.effectiveDate.valid then .undetermined
     else FactStatus.ofBool (({ year := 1985, month := 4, day := 1 } : Ymd).le f.effectiveDate)⟩

theorem art82_iff (f : Art82Facts) :
    art82.expected f = .established ↔
      f.effectiveDate.valid = true ∧
      ({ year := 1985, month := 4, day := 1 } : Ymd).le f.effectiveDate = true := by
  rcases f with ⟨d⟩
  unfold art82
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_established_iff, hv]

theorem art82_negated_iff (f : Art82Facts) :
    art82.expected f = .negated ↔
      f.effectiveDate.valid = true ∧
      ({ year := 1985, month := 4, day := 1 } : Ymd).le f.effectiveDate = false := by
  rcases f with ⟨d⟩
  unfold art82
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_negated_iff, hv]

theorem art82_edges :
    art82.expected ⟨{ year := 1985, month := 3, day := 31 }⟩ = .negated ∧
    art82.expected ⟨{ year := 1985, month := 4, day := 1 }⟩ = .established ∧
    art82.expected ⟨{ year := 1985, month := 4, day := 2 }⟩ = .established ∧
    art82.expected ⟨{ year := 1984, month := 12, day := 31 }⟩ = .negated ∧
    art82.expected ⟨{ year := 1985, month := 12, day := 31 }⟩ = .established ∧
    art82.expected ⟨{ year := 1990, month := 1, day := 1 }⟩ = .established ∧
    art82.expected ⟨{ year := 2020, month := 10, day := 17 }⟩ = .established ∧
    art82.expected ⟨{ year := 2020, month := 10, day := 18 }⟩ = .established ∧
    art82.expected ⟨{ year := 2021, month := 6, day := 1 }⟩ = .established ∧
    art82.expected ⟨{ year := 1985, month := 13, day := 1 }⟩ = .undetermined ∧
    art82.expected ⟨{ year := 1985, month := 2, day := 29 }⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art82.reading.source.provision.article.base,
      art82.reading.source.provision.paragraph) = (82, "1") := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCommencement
