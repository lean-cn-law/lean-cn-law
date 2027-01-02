import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四十二条：拘役的期限

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第四十二条：

拘役的期限，为一个月以上六个月以下。

本模块核验第42条拘役期限的闭区间：一个月以上六个月以下，即 1 至 6 个月（含本数，第九十九条“以上、以下”包括本数）。
拘役的执行方式（第43条）、刑期折抵（第44条）与数罪并罚时的拘役期限（第69条）不在本模型。

本模块不认定立法缺陷。具体拘役期限的宣告与折抵计算，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDetentionTermBounds

open CnLaw CnLaw.Organization

/-! ## 第42条：拘役期限的闭区间 -/

@[legal_model] structure DetentionTermFacts where
  /-- 拘役期限（月）。 -/
  detentionMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art42DetentionTermBounds :
    LegalModel (DetentionTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 42 "1"
       "拘役的期限，为一个月以上六个月以下。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故拘役期限为 1 至 6 个月的闭区间（含本数）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第42条拘役的期限须在 1 至 6 个月之间（含本数，第99条）。"
     scopeNote := "只核第42条拘役期限的闭区间（第99条以上以下包括本数）；拘役的执行方式（第43条）、刑期折抵（第44条）与数罪并罚时的拘役期限（第69条）不在本模型。"
     assumptions := ["期限以整月表示。"]
     externalFacts := ["拟宣告的拘役期限（月）。"] },
   fun f => FactStatus.ofBool (decide (1 ≤ f.detentionMonths ∧ f.detentionMonths ≤ 6))⟩

theorem art42_detention_term_bounds_iff (f : DetentionTermFacts) :
    art42DetentionTermBounds.expected f = .established ↔
      1 ≤ f.detentionMonths ∧ f.detentionMonths ≤ 6 := by
  unfold art42DetentionTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art42_detention_term_bounds_negated_iff (f : DetentionTermFacts) :
    art42DetentionTermBounds.expected f = .negated ↔
      f.detentionMonths < 1 ∨ 6 < f.detentionMonths := by
  unfold art42DetentionTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art42_detention_term_bounds_edges :
    art42DetentionTermBounds.expected ⟨0⟩ = .negated ∧
    art42DetentionTermBounds.expected ⟨1⟩ = .established ∧
    art42DetentionTermBounds.expected ⟨6⟩ = .established ∧
    art42DetentionTermBounds.expected ⟨7⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art42DetentionTermBounds.reading.source.provision.article.base,
        art42DetentionTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(42, "1")] := rfl

-- 核对辅助法源条号（第99条）。
example : art42DetentionTermBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalDetentionTermBounds
