import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百二十三条：故意破坏界碑、界桩、永久性测量标志罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第三百二十三条：

故意破坏国家边境的界碑、界桩或者永久性测量标志的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第323条：
构成要件为“故意破坏国家边境的界碑、界桩 ∨ 故意破坏永久性测量标志”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役不在本模型。

本模块不认定立法缺陷。“国家边境的界碑、界桩”“永久性测量标志”“故意破坏”的认定、自首立功、数罪并罚
与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDestroyingBorderMarkers

open CnLaw CnLaw.Organization

/-! ## 一、第323条：故意破坏界碑、界桩、永久性测量标志罪的构成要件 -/

@[legal_model] structure DestroyingBorderMarkersFacts where
  /-- 故意破坏国家边境的界碑、界桩。 -/
  intentionallyDestroysBorderBoundaryMarkerOrPost : FactStatus
  /-- 故意破坏永久性测量标志。 -/
  intentionallyDestroysPermanentSurveyingMarker : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art323Elements :
    LegalModel (DestroyingBorderMarkersFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 323 "1"
       "故意破坏国家边境的界碑、界桩或者永久性测量标志的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "故意破坏国家边境的界碑、界桩 ∨ 故意破坏永久性测量标志的，第323条故意破坏界碑、界桩、永久性测量标志罪的构成要件成立；两种对象均未破坏的不成立。"
     scopeNote := "只核第323条的构成要件：故意破坏国家边境的界碑、界桩 ∨ 永久性测量标志；“界碑、界桩”“永久性测量标志”“故意破坏”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否故意破坏国家边境的界碑、界桩，是否故意破坏永久性测量标志。"] },
   fun f =>
     f.intentionallyDestroysBorderBoundaryMarkerOrPost.or
       f.intentionallyDestroysPermanentSurveyingMarker⟩

theorem art323_elements_iff (f : DestroyingBorderMarkersFacts) :
    art323Elements.expected f = .established ↔
      (f.intentionallyDestroysBorderBoundaryMarkerOrPost = .established ∨
        f.intentionallyDestroysPermanentSurveyingMarker = .established) := by
  unfold art323Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art323_elements_negated_iff (f : DestroyingBorderMarkersFacts) :
    art323Elements.expected f = .negated ↔
      (f.intentionallyDestroysBorderBoundaryMarkerOrPost = .negated ∧
        f.intentionallyDestroysPermanentSurveyingMarker = .negated) := by
  unfold art323Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art323_elements_edges :
    art323Elements.expected ⟨.established, .negated⟩ = .established ∧
    art323Elements.expected ⟨.negated, .established⟩ = .established ∧
    art323Elements.expected ⟨.negated, .negated⟩ = .negated ∧
    art323Elements.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art323Elements.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第323条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure DestroyingBorderMarkersFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art323FixedTermBounds :
    LegalModel (DestroyingBorderMarkersFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 323 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第323条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第323条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第323条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art323_fixed_term_bounds_iff (f : DestroyingBorderMarkersFixedTermFacts) :
    art323FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art323FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art323_fixed_term_bounds_negated_iff (f : DestroyingBorderMarkersFixedTermFacts) :
    art323FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art323FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art323_fixed_term_bounds_edges :
    art323FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art323FixedTermBounds.expected ⟨6⟩ = .established ∧
    art323FixedTermBounds.expected ⟨36⟩ = .established ∧
    art323FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art323Elements.reading.source.provision.article.base,
        art323Elements.reading.source.provision.paragraph),
      (art323FixedTermBounds.reading.source.provision.article.base,
        art323FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(323, "1"), (323, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art323FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalDestroyingBorderMarkers
