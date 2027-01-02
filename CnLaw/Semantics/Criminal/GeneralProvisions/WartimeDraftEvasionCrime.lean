import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百七十六条：战时拒绝、逃避征召、军事训练罪、战时拒绝、逃避服役罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第七章（危害国防利益罪）第三百七十六条（两款）：

第一款：预备役人员战时拒绝、逃避征召或者军事训练，情节严重的，处三年以下有期徒刑或者拘役。
第二款：公民战时拒绝、逃避服役，情节严重的，处二年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」分别核验第376条两款：
第1款构成要件为“预备役人员 ∧ 战时拒绝、逃避征召或者军事训练 ∧ 情节严重”；
第2款构成要件为“公民 ∧ 战时拒绝、逃避服役 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；二年以下 = 6 至 24 个月）。拘役不在本模型。

本模块不认定立法缺陷。“预备役人员”“战时”“征召”“军事训练”“服役”“情节严重”的认定、自首立功、
数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalWartimeDraftEvasion

open CnLaw CnLaw.Organization

/-! ## 一、第376条第1款：战时拒绝、逃避征召、军事训练罪的构成要件 -/

@[legal_model] structure ReserveDraftEvasionFacts where
  /-- 预备役人员。 -/
  isReservePersonnel : FactStatus
  /-- 战时拒绝、逃避征召或者军事训练。 -/
  refusesOrEvadesCallUpOrTrainingInWartime : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art376Para1Elements :
    LegalModel (ReserveDraftEvasionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 376 "1"
       "预备役人员战时拒绝、逃避征召或者军事训练，情节严重的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "预备役人员 ∧ 战时拒绝、逃避征召或者军事训练 ∧ 情节严重的，第376条第1款战时拒绝、逃避征召、军事训练罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第376条第1款的构成要件：“预备役人员”“战时”“征召”“军事训练”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为预备役人员，是否战时拒绝、逃避征召或者军事训练，是否情节严重。"] },
   fun f =>
     (f.isReservePersonnel.and f.refusesOrEvadesCallUpOrTrainingInWartime).and
       f.seriousCircumstances⟩

theorem art376_para1_elements_iff (f : ReserveDraftEvasionFacts) :
    art376Para1Elements.expected f = .established ↔
      (f.isReservePersonnel = .established ∧
        f.refusesOrEvadesCallUpOrTrainingInWartime = .established ∧
          f.seriousCircumstances = .established) := by
  unfold art376Para1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art376_para1_elements_negated_iff (f : ReserveDraftEvasionFacts) :
    art376Para1Elements.expected f = .negated ↔
      (f.isReservePersonnel = .negated ∨
        f.refusesOrEvadesCallUpOrTrainingInWartime = .negated ∨
          f.seriousCircumstances = .negated) := by
  unfold art376Para1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art376_para1_elements_edges :
    art376Para1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art376Para1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art376Para1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art376Para1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art376Para1Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art376Para1Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第376条第1款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure ReserveDraftEvasionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art376Para1FixedTermBounds :
    LegalModel (ReserveDraftEvasionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 376 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第376条第1款三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第376条第1款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第376条第1款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art376_para1_fixed_term_bounds_iff (f : ReserveDraftEvasionFixedTermFacts) :
    art376Para1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art376Para1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art376_para1_fixed_term_bounds_negated_iff (f : ReserveDraftEvasionFixedTermFacts) :
    art376Para1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art376Para1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art376_para1_fixed_term_bounds_edges :
    art376Para1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art376Para1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art376Para1FixedTermBounds.expected ⟨36⟩ = .established ∧
    art376Para1FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第376条第2款：战时拒绝、逃避服役罪的构成要件 -/

@[legal_model] structure WartimeMilitaryServiceEvasionFacts where
  /-- 公民。 -/
  isCitizen : FactStatus
  /-- 战时拒绝、逃避服役。 -/
  refusesOrEvadesMilitaryServiceInWartime : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art376Para2Elements :
    LegalModel (WartimeMilitaryServiceEvasionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 376 "2"
       "公民战时拒绝、逃避服役，情节严重的，处二年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "公民 ∧ 战时拒绝、逃避服役 ∧ 情节严重的，第376条第2款战时拒绝、逃避服役罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第376条第2款的构成要件：“公民”“战时”“服役”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为公民，是否战时拒绝、逃避服役，是否情节严重。"] },
   fun f =>
     (f.isCitizen.and f.refusesOrEvadesMilitaryServiceInWartime).and f.seriousCircumstances⟩

theorem art376_para2_elements_iff (f : WartimeMilitaryServiceEvasionFacts) :
    art376Para2Elements.expected f = .established ↔
      (f.isCitizen = .established ∧
        f.refusesOrEvadesMilitaryServiceInWartime = .established ∧
          f.seriousCircumstances = .established) := by
  unfold art376Para2Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art376_para2_elements_negated_iff (f : WartimeMilitaryServiceEvasionFacts) :
    art376Para2Elements.expected f = .negated ↔
      (f.isCitizen = .negated ∨ f.refusesOrEvadesMilitaryServiceInWartime = .negated ∨
        f.seriousCircumstances = .negated) := by
  unfold art376Para2Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art376_para2_elements_edges :
    art376Para2Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art376Para2Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art376Para2Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art376Para2Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art376Para2Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art376Para2Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 四、第376条第2款有期徒刑幅度：二年以下 = 6–24 个月（第45条、第99条） -/

@[legal_model] structure WartimeMilitaryServiceEvasionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art376Para2FixedTermBounds :
    LegalModel (WartimeMilitaryServiceEvasionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 376 "2"
       "处二年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第376条第2款二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第376条第2款“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第376条第2款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art376_para2_fixed_term_bounds_iff (f : WartimeMilitaryServiceEvasionFixedTermFacts) :
    art376Para2FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art376Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art376_para2_fixed_term_bounds_negated_iff
    (f : WartimeMilitaryServiceEvasionFixedTermFacts) :
    art376Para2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art376Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art376_para2_fixed_term_bounds_edges :
    art376Para2FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art376Para2FixedTermBounds.expected ⟨6⟩ = .established ∧
    art376Para2FixedTermBounds.expected ⟨24⟩ = .established ∧
    art376Para2FixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art376Para1Elements.reading.source.provision.article.base,
        art376Para1Elements.reading.source.provision.paragraph),
      (art376Para1FixedTermBounds.reading.source.provision.article.base,
        art376Para1FixedTermBounds.reading.source.provision.paragraph),
      (art376Para2Elements.reading.source.provision.article.base,
        art376Para2Elements.reading.source.provision.paragraph),
      (art376Para2FixedTermBounds.reading.source.provision.article.base,
        art376Para2FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(376, "1"), (376, "1"), (376, "2"), (376, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art376Para1FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art376Para2FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalWartimeDraftEvasion
