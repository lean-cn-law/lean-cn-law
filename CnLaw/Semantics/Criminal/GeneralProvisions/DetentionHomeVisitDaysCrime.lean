import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四十三条：拘役的执行与每月回家的天数

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第四十三条：

被判处拘役的犯罪分子，由公安机关就近执行。

在执行期间，被判处拘役的犯罪分子每月可以回家一天至两天；参加劳动的，可以酌量发给报酬。

本模块核验第43条第二款“每月可以回家一天至两天”的天数区间：获准回家的，每月回家天数为 1 至 2 天（含本数）。
是否准许回家（“可以”）的裁量、参加劳动酌量发给报酬、由公安机关就近执行的执行机关安排，不在本模型。

本模块不认定立法缺陷。“被判处拘役的犯罪分子”“每月可以回家”“酌量发给报酬”的认定与裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDetentionHomeVisitDays

open CnLaw CnLaw.Organization

/-! ## 第43条第二款：每月回家天数的区间 -/

@[legal_model] structure DetentionHomeVisitFacts where
  /-- 每月获准回家天数。 -/
  homeVisitDaysPerMonth : Nat
  deriving DecidableEq, Repr

@[legal_model] def art43HomeVisitDaysBounds :
    LegalModel (DetentionHomeVisitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 43 "2"
       "在执行期间，被判处拘役的犯罪分子每月可以回家一天至两天；参加劳动的，可以酌量发给报酬。"
     methods := [.literal]
     conclusion := "被判处拘役的犯罪分子每月回家的天数须在 1 至 2 天之间（含本数）。"
     scopeNote := "只核第43条第二款“每月可以回家一天至两天”的天数区间（1 至 2 天，含本数）；是否准许回家的裁量、酌量发给报酬与执行机关安排不在本模型。"
     externalFacts := ["每月获准回家的天数。"] },
   fun f => FactStatus.ofBool (decide (1 ≤ f.homeVisitDaysPerMonth ∧ f.homeVisitDaysPerMonth ≤ 2))⟩

theorem art43_home_visit_days_bounds_iff (f : DetentionHomeVisitFacts) :
    art43HomeVisitDaysBounds.expected f = .established ↔
      1 ≤ f.homeVisitDaysPerMonth ∧ f.homeVisitDaysPerMonth ≤ 2 := by
  unfold art43HomeVisitDaysBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art43_home_visit_days_bounds_negated_iff (f : DetentionHomeVisitFacts) :
    art43HomeVisitDaysBounds.expected f = .negated ↔
      f.homeVisitDaysPerMonth < 1 ∨ 2 < f.homeVisitDaysPerMonth := by
  unfold art43HomeVisitDaysBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art43_home_visit_days_bounds_edges :
    art43HomeVisitDaysBounds.expected ⟨0⟩ = .negated ∧
    art43HomeVisitDaysBounds.expected ⟨1⟩ = .established ∧
    art43HomeVisitDaysBounds.expected ⟨2⟩ = .established ∧
    art43HomeVisitDaysBounds.expected ⟨3⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art43HomeVisitDaysBounds.reading.source.provision.article.base,
        art43HomeVisitDaysBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(43, "2")] := rfl

end CnLaw.Semantics.CriminalDetentionHomeVisitDays
