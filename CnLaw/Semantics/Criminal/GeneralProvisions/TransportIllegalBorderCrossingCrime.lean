import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百二十一条：运送他人偷越国（边）境罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百二十一条第一款：运送他人偷越国（边）境的，处五年以下有期徒刑、拘役或者管制，并处罚金；
有下列情形之一的，处五年以上十年以下有期徒刑，并处罚金：
（一）多次实施运送行为或者运送人数众多的；
（二）所使用的船只、车辆等交通工具不具备必要的安全条件，足以造成严重后果的；
（三）违法所得数额巨大的；
（四）有其他特别严重情节的。
第二款：在运送他人偷越国（边）境中造成被运送人重伤、死亡，或者以暴力、威胁方法抗拒检查的，
处七年以上有期徒刑，并处罚金。
第三款：犯前两款罪，对被运送人有杀害、伤害、强奸、拐卖等犯罪行为，或者对检查人员有杀害、
伤害等犯罪行为的，依照数罪并罚的规定处罚。

本模块按「第1款构成要件 → 第1款四项加重情形 → 第1款两档法定刑 →
第1款基本档、加重档有期徒刑幅度 → 第2款结果加重与暴力抗拒检查情形 →
第2款七年以上有期徒刑幅度 → 第3款数罪并罚规则」核验第321条：
第1款构成要件为“运送他人 ∧ 被运送者偷越国（边）境”；
四项加重情形中第（一）至（三）项为列举情形，第（四）项“其他特别严重情节”为兜底，
第（一）项本身为“多次实施运送行为 ∨ 运送人数众多”的选择关系；
第1款两档法定刑为基本档（五年以下有期徒刑、拘役或者管制）与加重档（五年以上十年以下有期徒刑），互斥；
第2款为“在运送他人偷越国（边）境中 ∧（造成被运送人重伤 ∨ 死亡 ∨ 以暴力、威胁方法抗拒检查）”；
第2款法定刑为七年以上有期徒刑；
有期徒刑月数依第45条与第99条核定（基本档 6–60 个月、加重档 60–120 个月、
第2款 84–180 个月）；拘役、管制与附加刑不在本模型。

本模块不认定立法缺陷。“运送他人”“偷越国（边）境”“多次实施运送行为”“运送人数众多”
“具备必要的安全条件，足以造成严重后果”“违法所得数额巨大”“其他特别严重情节”“重伤、死亡”
“暴力、威胁方法”“抗拒检查”“杀害、伤害、强奸、拐卖等犯罪行为”的认定，拘役、管制与罚金，
自首立功、数罪并罚的具体刑期计算与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalTransportIllegalBorderCrossing

open CnLaw CnLaw.Organization

/-! ## 一、第321条第1款：运送他人偷越国（边）境罪的构成要件 -/

@[legal_model] structure TransportBorderCrossingFacts where
  /-- 实施了运送他人的行为。 -/
  transportsOthers : FactStatus
  /-- 被运送者偷越国（边）境。 -/
  othersCrossBorderIllegally : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art321_1Elements :
    LegalModel (TransportBorderCrossingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 321 "1"
       "运送他人偷越国（边）境的，处五年以下有期徒刑、拘役或者管制，并处罚金；有下列情形之一的，处五年以上十年以下有期徒刑，并处罚金："
     methods := [.literal]
     conclusion := "运送他人并且被运送者偷越国（边）境的，第321条第1款运送他人偷越国（边）境罪的构成要件成立；运送他人行为或者被运送者偷越国（边）境任一不成立的不成立。"
     scopeNote := "只核第321条第1款的构成要件：运送他人 ∧ 被运送者偷越国（边）境；“运送他人”“偷越国（边）境”的认定与运送行为的具体方式由外部事实或有权解释核定。"
     externalFacts := ["是否实施了运送他人的行为，被运送者是否偷越国（边）境。"] },
   fun f => f.transportsOthers.and f.othersCrossBorderIllegally⟩

theorem art321_1_elements_iff (f : TransportBorderCrossingFacts) :
    art321_1Elements.expected f = .established ↔
      f.transportsOthers = .established ∧
        f.othersCrossBorderIllegally = .established := by
  unfold art321_1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art321_1_elements_negated_iff (f : TransportBorderCrossingFacts) :
    art321_1Elements.expected f = .negated ↔
      f.transportsOthers = .negated ∨
        f.othersCrossBorderIllegally = .negated := by
  unfold art321_1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art321_1_elements_edges :
    art321_1Elements.expected ⟨.established, .established⟩ = .established ∧
    art321_1Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art321_1Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art321_1Elements.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art321_1Elements.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 二、第321条第1款：四项加重情形（第（四）项为兜底） -/

@[legal_model] structure TransportAggravatingFacts where
  /-- 第（一）项前半：多次实施运送行为。 -/
  transportsRepeatedly : FactStatus
  /-- 第（一）项后半：运送人数众多。 -/
  transportsManyPersons : FactStatus
  /-- 第（二）项：所使用的船只、车辆等交通工具不具备必要的安全条件，足以造成严重后果。 -/
  unsafeTransportVehicles : FactStatus
  /-- 第（三）项：违法所得数额巨大。 -/
  hugeIllegalProceeds : FactStatus
  /-- 第（四）项：有其他特别严重情节（兜底）。 -/
  otherEspeciallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第321条第1款四项加重情形：第（一）至（三）项列举情形与第（四）项兜底情形为选择关系；
第（一）项“多次实施运送行为或者运送人数众多”本身也是选择关系。 -/
@[legal_model] def art321_1AggravatingCircumstances :
    LegalModel (TransportAggravatingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 321 "1"
       "有下列情形之一的，处五年以上十年以下有期徒刑，并处罚金：（一）多次实施运送行为或者运送人数众多的；（二）所使用的船只、车辆等交通工具不具备必要的安全条件，足以造成严重后果的；（三）违法所得数额巨大的；（四）有其他特别严重情节的。"
     methods := [.literal]
     conclusion := "具有第321条第1款第（一）至（四）项所列情形之一的，四项加重情形成立；第（一）至（四）项均不成立的不成立；第（四）项为兜底条款，本模型不将其收窄。"
     scopeNote := "只核第321条第1款四项加重情形的选择关系：第（一）至（三）项为列举情形，第（四）项“其他特别严重情节”为兜底；第（一）项包含“多次实施运送行为 ∨ 运送人数众多”两个选项；各项的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于第321条第1款第（一）至（四）项所列情形之一。"] },
   fun f =>
     ((((f.transportsRepeatedly.or f.transportsManyPersons).or
        f.unsafeTransportVehicles).or f.hugeIllegalProceeds).or
      f.otherEspeciallySeriousCircumstances)⟩

theorem art321_1_aggravating_circumstances_iff
    (f : TransportAggravatingFacts) :
    art321_1AggravatingCircumstances.expected f = .established ↔
      f.transportsRepeatedly = .established ∨
        f.transportsManyPersons = .established ∨
        f.unsafeTransportVehicles = .established ∨
        f.hugeIllegalProceeds = .established ∨
        f.otherEspeciallySeriousCircumstances = .established := by
  unfold art321_1AggravatingCircumstances
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art321_1_aggravating_circumstances_negated_iff
    (f : TransportAggravatingFacts) :
    art321_1AggravatingCircumstances.expected f = .negated ↔
      f.transportsRepeatedly = .negated ∧
        f.transportsManyPersons = .negated ∧
        f.unsafeTransportVehicles = .negated ∧
        f.hugeIllegalProceeds = .negated ∧
        f.otherEspeciallySeriousCircumstances = .negated := by
  unfold art321_1AggravatingCircumstances
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art321_1_aggravating_circumstances_edges :
    art321_1AggravatingCircumstances.expected
        ⟨.established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art321_1AggravatingCircumstances.expected
        ⟨.negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art321_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art321_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art321_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art321_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art321_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .undetermined⟩ = .undetermined ∧
    art321_1AggravatingCircumstances.expected
        ⟨.established, .negated, .negated, .negated, .undetermined⟩ = .established := by
  decide

/-! ## 三、第321条第1款：两档法定刑（基本档与加重档） -/

@[legal_model] structure TransportPenaltyFacts where
  /-- 第321条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 具有第321条第1款第（一）至（四）项加重情形之一。 -/
  aggravatingCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第321条第1款两档法定刑分量：第一分量为“五年以下有期徒刑、拘役或者管制，并处罚金”基本档，
第二分量为“有下列情形之一的，处五年以上十年以下有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art321_1PenaltyTiers :
    LegalModel (TransportPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 321 "1"
       "运送他人偷越国（边）境的，处五年以下有期徒刑、拘役或者管制，并处罚金；有下列情形之一的，处五年以上十年以下有期徒刑，并处罚金："
     methods := [.literal, .systematic]
     conclusion := "第321条第1款构成要件成立且不具有四项加重情形之一的，处五年以下有期徒刑、拘役或者管制，并处罚金；构成要件成立且具有四项加重情形之一的，处五年以上十年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第321条第1款两档法定刑选择；加重情形中第（四）项的认定、拘役、管制、罚金与宣告刑裁量不在本模型。"
     externalFacts := ["第321条第1款的构成要件是否成立，是否具有第（一）至（四）项加重情形之一。"] },
   fun f =>
     (f.elementsEstablished.and f.aggravatingCircumstances.not,
      f.elementsEstablished.and f.aggravatingCircumstances)⟩

theorem art321_1_penalty_tiers_iff (f : TransportPenaltyFacts) :
    ((art321_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.aggravatingCircumstances = .negated) ∧
    ((art321_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.aggravatingCircumstances = .established) := by
  unfold art321_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art321_1_penalty_tiers_negated_iff (f : TransportPenaltyFacts) :
    ((art321_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.aggravatingCircumstances = .established) ∧
    ((art321_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.aggravatingCircumstances = .negated) := by
  unfold art321_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art321_1_penalty_tiers_exclusive (f : TransportPenaltyFacts) :
    ¬ ((art321_1PenaltyTiers.expected f).1 = .established ∧
        (art321_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art321_1_penalty_tiers_edges :
    (art321_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art321_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art321_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art321_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art321_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art321_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art321_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art321_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 四、第321条第1款有期徒刑幅度：基本档 6–60 月、加重档 60–120 月（第45条、第99条） -/

@[legal_model] structure TransportFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art321_1BasicFixedTermBounds :
    LegalModel (TransportFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 321 "1"
       "处五年以下有期徒刑、拘役或者管制，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第321条第1款基本档“五年以下有期徒刑”的闭区间为6至60个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下为6至60个月且上限60个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第321条第1款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第321条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art321_1_basic_fixed_term_bounds_iff (f : TransportFixedTermFacts) :
    art321_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art321_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art321_1_basic_fixed_term_bounds_negated_iff
    (f : TransportFixedTermFacts) :
    art321_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art321_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art321_1_basic_fixed_term_bounds_edges :
    art321_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art321_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art321_1BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art321_1BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art321_1AggravatedFixedTermBounds :
    LegalModel (TransportFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 321 "1"
       "有下列情形之一的，处五年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第321条第1款加重档“五年以上十年以下”的闭区间为60至120个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故五年以上十年以下为60至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第321条第1款加重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第321条第1款加重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art321_1_aggravated_fixed_term_bounds_iff
    (f : TransportFixedTermFacts) :
    art321_1AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art321_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art321_1_aggravated_fixed_term_bounds_negated_iff
    (f : TransportFixedTermFacts) :
    art321_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art321_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art321_1_aggravated_fixed_term_bounds_edges :
    art321_1AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art321_1AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art321_1AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art321_1AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 五、第321条第2款：结果加重与暴力抗拒检查情形 -/

@[legal_model] structure TransportParagraphTwoFacts where
  /-- 在运送他人偷越国（边）境中。 -/
  inTransportProcess : FactStatus
  /-- 造成被运送人重伤。 -/
  causesSeriousInjury : FactStatus
  /-- 造成被运送人死亡。 -/
  causesDeath : FactStatus
  /-- 以暴力、威胁方法抗拒检查。 -/
  resistsInspectionByViolenceOrThreat : FactStatus
  deriving DecidableEq, Repr

/-- 第321条第2款：在运送他人偷越国（边）境中，造成被运送人重伤、死亡，或者以暴力、威胁方法
抗拒检查的，属于第2款加重情形。 -/
@[legal_model] def art321_2SeriousConsequenceOrResistance :
    LegalModel (TransportParagraphTwoFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 321 "2"
       "在运送他人偷越国（边）境中造成被运送人重伤、死亡，或者以暴力、威胁方法抗拒检查的，处七年以上有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "在运送他人偷越国（边）境中，造成被运送人重伤、死亡或者以暴力、威胁方法抗拒检查的，第321条第2款加重情形成立；不在运送他人偷越国（边）境中或者上述情形均不成立的不成立。"
     scopeNote := "只核第321条第2款加重情形的适用条件：在运送他人偷越国（边）境中 ∧（造成被运送人重伤 ∨ 死亡 ∨ 以暴力、威胁方法抗拒检查）；“重伤”“死亡”“暴力、威胁方法”“抗拒检查”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在运送他人偷越国（边）境中，是否造成被运送人重伤、死亡，是否以暴力、威胁方法抗拒检查。"] },
   fun f =>
     f.inTransportProcess.and
       (f.causesSeriousInjury.or (f.causesDeath.or f.resistsInspectionByViolenceOrThreat))⟩

theorem art321_2_serious_consequence_or_resistance_iff
    (f : TransportParagraphTwoFacts) :
    art321_2SeriousConsequenceOrResistance.expected f = .established ↔
      f.inTransportProcess = .established ∧
        (f.causesSeriousInjury = .established ∨
          f.causesDeath = .established ∨
          f.resistsInspectionByViolenceOrThreat = .established) := by
  unfold art321_2SeriousConsequenceOrResistance
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art321_2_serious_consequence_or_resistance_negated_iff
    (f : TransportParagraphTwoFacts) :
    art321_2SeriousConsequenceOrResistance.expected f = .negated ↔
      f.inTransportProcess = .negated ∨
        (f.causesSeriousInjury = .negated ∧
          f.causesDeath = .negated ∧
          f.resistsInspectionByViolenceOrThreat = .negated) := by
  unfold art321_2SeriousConsequenceOrResistance
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art321_2_serious_consequence_or_resistance_edges :
    art321_2SeriousConsequenceOrResistance.expected
        ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art321_2SeriousConsequenceOrResistance.expected
        ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art321_2SeriousConsequenceOrResistance.expected
        ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art321_2SeriousConsequenceOrResistance.expected
        ⟨.negated, .established, .negated, .negated⟩ = .negated ∧
    art321_2SeriousConsequenceOrResistance.expected
        ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art321_2SeriousConsequenceOrResistance.expected
        ⟨.established, .undetermined, .negated, .negated⟩ = .undetermined ∧
    art321_2SeriousConsequenceOrResistance.expected
        ⟨.established, .established, .negated, .undetermined⟩ = .established ∧
    art321_2SeriousConsequenceOrResistance.expected
        ⟨.undetermined, .established, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 六、第321条第2款有期徒刑幅度：七年以上 84–180 月（第45条、第99条） -/

@[legal_model] def art321_2FixedTermBounds :
    LegalModel (TransportFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 321 "2"
       "处七年以上有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第321条第2款“七年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故七年以上有期徒刑的下限为84个月，七年整本身在幅度内。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第321条第2款“七年以上有期徒刑”的宣告刑月数须在 84 至 180 个月之间（第99条“以上”包括本数，第45条有期徒刑十五年上限）；罚金不在本模型。"
     scopeNote := "只核第321条第2款有期徒刑的闭区间（第45条十五年上限、第99条“以上”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art321_2_fixed_term_bounds_iff (f : TransportFixedTermFacts) :
    art321_2FixedTermBounds.expected f = .established ↔
      84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art321_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art321_2_fixed_term_bounds_negated_iff (f : TransportFixedTermFacts) :
    art321_2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 84 ∨ 180 < f.sentencedMonths := by
  unfold art321_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art321_2_fixed_term_bounds_edges :
    art321_2FixedTermBounds.expected ⟨83⟩ = .negated ∧
    art321_2FixedTermBounds.expected ⟨84⟩ = .established ∧
    art321_2FixedTermBounds.expected ⟨180⟩ = .established ∧
    art321_2FixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 七、第321条第3款：数罪并罚规则的适用条件 -/

@[legal_model] structure TransportCombinedPunishmentFacts where
  /-- 犯第321条第1款、第2款之罪。 -/
  commitsParagraphOneOrTwoCrime : FactStatus
  /-- 对被运送人有杀害、伤害、强奸、拐卖等犯罪行为。 -/
  crimesAgainstTransportedPersons : FactStatus
  /-- 对检查人员有杀害、伤害等犯罪行为。 -/
  crimesAgainstInspectors : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art321_3CombinedPunishmentRule :
    LegalModel (TransportCombinedPunishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 321 "3"
       "犯前两款罪，对被运送人有杀害、伤害、强奸、拐卖等犯罪行为，或者对检查人员有杀害、伤害等犯罪行为的，依照数罪并罚的规定处罚。"
     methods := [.literal]
     conclusion := "犯第321条第1款、第2款之罪，并且对被运送人有杀害、伤害、强奸、拐卖等犯罪行为或者对检查人员有杀害、伤害等犯罪行为的，第321条第3款数罪并罚规则成立，依照数罪并罚的规定处罚；前两款罪不成立或者两类犯罪行为均不成立的不成立。"
     scopeNote := "只核第321条第3款数罪并罚规则的适用条件：犯前两款罪 ∧（对被运送人有杀害、伤害、强奸、拐卖等犯罪行为 ∨ 对检查人员有杀害、伤害等犯罪行为）；“等犯罪行为”保留为兜底，具体犯罪行为的认定与第69条数罪并罚的具体刑期计算由外部规范或事实核定。"
     externalFacts := ["是否犯第321条第1款、第2款之罪，是否对被运送人有杀害、伤害、强奸、拐卖等犯罪行为，是否对检查人员有杀害、伤害等犯罪行为。"] },
   fun f =>
     f.commitsParagraphOneOrTwoCrime.and
       (f.crimesAgainstTransportedPersons.or f.crimesAgainstInspectors)⟩

theorem art321_3_combined_punishment_rule_iff
    (f : TransportCombinedPunishmentFacts) :
    art321_3CombinedPunishmentRule.expected f = .established ↔
      f.commitsParagraphOneOrTwoCrime = .established ∧
        (f.crimesAgainstTransportedPersons = .established ∨
          f.crimesAgainstInspectors = .established) := by
  unfold art321_3CombinedPunishmentRule
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art321_3_combined_punishment_rule_negated_iff
    (f : TransportCombinedPunishmentFacts) :
    art321_3CombinedPunishmentRule.expected f = .negated ↔
      f.commitsParagraphOneOrTwoCrime = .negated ∨
        (f.crimesAgainstTransportedPersons = .negated ∧
          f.crimesAgainstInspectors = .negated) := by
  unfold art321_3CombinedPunishmentRule
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art321_3_combined_punishment_rule_edges :
    art321_3CombinedPunishmentRule.expected ⟨.established, .established, .negated⟩ = .established ∧
    art321_3CombinedPunishmentRule.expected ⟨.established, .negated, .established⟩ = .established ∧
    art321_3CombinedPunishmentRule.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art321_3CombinedPunishmentRule.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art321_3CombinedPunishmentRule.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art321_3CombinedPunishmentRule.expected ⟨.negated, .undetermined, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art321_1Elements.reading.source.provision.article.base,
        art321_1Elements.reading.source.provision.paragraph),
      (art321_1AggravatingCircumstances.reading.source.provision.article.base,
        art321_1AggravatingCircumstances.reading.source.provision.paragraph),
      (art321_1PenaltyTiers.reading.source.provision.article.base,
        art321_1PenaltyTiers.reading.source.provision.paragraph),
      (art321_1BasicFixedTermBounds.reading.source.provision.article.base,
        art321_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art321_1AggravatedFixedTermBounds.reading.source.provision.article.base,
        art321_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art321_2SeriousConsequenceOrResistance.reading.source.provision.article.base,
        art321_2SeriousConsequenceOrResistance.reading.source.provision.paragraph),
      (art321_2FixedTermBounds.reading.source.provision.article.base,
        art321_2FixedTermBounds.reading.source.provision.paragraph),
      (art321_3CombinedPunishmentRule.reading.source.provision.article.base,
        art321_3CombinedPunishmentRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(321, "1"), (321, "1"), (321, "1"), (321, "1"),
       (321, "1"), (321, "2"), (321, "2"), (321, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art321_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art321_1AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art321_2FixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalTransportIllegalBorderCrossing
