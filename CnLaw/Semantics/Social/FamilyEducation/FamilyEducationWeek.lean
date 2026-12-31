import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国家庭教育促进法》第十三条：全国家庭教育宣传周

现行《中华人民共和国家庭教育促进法》（`cn_06_028`，2021-10-23 通过，2022-01-01 施行）第十三条：

每年5月15日国际家庭日所在周为全国家庭教育宣传周。

本模块核验第13条：国际家庭日为每年5月15日（有效公历日期 Ymd） ∧ 该日所在周为全国家庭教育宣传周 → 第13条要求成立。
所在周的计算与宣传周具体日期范围由外部日历或有权解释核定。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure FamilyEducationWeekFacts where
  /-- 国际家庭日日期（年月日）。 -/
  internationalFamilyDay : Ymd
  /-- 该日所在周为全国家庭教育宣传周。 -/
  weekDesignatedNationalFamilyEducationWeek : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13FamilyEducationWeek :
    LegalModel (FamilyEducationWeekFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_028", "2022-01-01"⟩ 13 "1"
       "每年5月15日国际家庭日所在周为全国家庭教育宣传周。"
     methods := [.literal]
     conclusion := "国际家庭日为有效的每年5月15日 ∧ 该日所在周为全国家庭教育宣传周的，第13条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第13条两要件：5月15日日期精确校验（valid 且 month=5 ∧ day=15）与所在周指定为宣传周的认定由外部事实或有权解释核定。"
     externalFacts := ["国际家庭日日期（须为有效公历日期且月份为5、日为15），该日所在周是否为全国家庭教育宣传周。"] },
   fun f =>
     (FactStatus.ofBool (decide (f.internationalFamilyDay.valid ∧
        f.internationalFamilyDay.month = 5 ∧ f.internationalFamilyDay.day = 15))).and
        f.weekDesignatedNationalFamilyEducationWeek⟩

theorem art13_family_education_week_iff (f : FamilyEducationWeekFacts) :
    art13FamilyEducationWeek.expected f = .established ↔
      (f.internationalFamilyDay.valid = true ∧
        f.internationalFamilyDay.month = 5 ∧
        f.internationalFamilyDay.day = 15 ∧
        f.weekDesignatedNationalFamilyEducationWeek = .established) := by
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by
    cases b <;> decide
  simp only [art13FamilyEducationWeek, FactStatus.and_eq_established_iff, hb, decide_eq_true_eq, and_assoc]

theorem art13_family_education_week_negated_iff (f : FamilyEducationWeekFacts) :
    art13FamilyEducationWeek.expected f = .negated ↔
      (¬(f.internationalFamilyDay.valid = true ∧
        f.internationalFamilyDay.month = 5 ∧
        f.internationalFamilyDay.day = 15) ∨
        f.weekDesignatedNationalFamilyEducationWeek = .negated) := by
  have hbn (b : Bool) : FactStatus.ofBool b = .negated ↔ b = false := by
    cases b <;> decide
  simp only [art13FamilyEducationWeek, FactStatus.and_eq_negated_iff, hbn]
  simp

theorem art13_family_education_week_edges :
    art13FamilyEducationWeek.expected ⟨⟨2026, 5, 15⟩, .established⟩ = .established ∧
    art13FamilyEducationWeek.expected ⟨⟨2026, 5, 14⟩, .established⟩ = .negated ∧
    art13FamilyEducationWeek.expected ⟨⟨2026, 5, 15⟩, .negated⟩ = .negated ∧
    art13FamilyEducationWeek.expected ⟨⟨2026, 5, 15⟩, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art13FamilyEducationWeek.reading.source.provision.article.base,
        art13FamilyEducationWeek.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(13, "1")] := rfl

end CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek
