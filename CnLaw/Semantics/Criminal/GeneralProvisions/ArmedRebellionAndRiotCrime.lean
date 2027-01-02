import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百零四条：武装叛乱、暴乱罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一章第一百零四条：

第一款：组织、策划、实施武装叛乱或者武装暴乱的，对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑；对积极参加的，处三年以上十年以下有期徒刑；对其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。

第二款：策动、胁迫、勾引、收买国家机关工作人员、武装部队人员、人民警察、民兵进行武装叛乱或者武装暴乱的，依照前款的规定从重处罚。

本模块按「构成要件」核验第104条：
第一款构成要件为“组织、策划、实施 ∧ 武装叛乱或者武装暴乱”；
第二款构成要件为“策动、胁迫、勾引、收买国家机关工作人员、武装部队人员、人民警察、民兵 ∧ 进行武装叛乱或者武装暴乱”，依照第一款的规定从重处罚。
第一款三类人员（首要分子或者罪行重大的、积极参加的、其他参加的）各自的法定刑档次与“从重处罚”的幅度不在本模型。

本模块不认定立法缺陷。“组织、策划、实施”“武装叛乱或者武装暴乱”“策动、胁迫、勾引、收买”“国家机关工作人员、武装部队人员、人民警察、民兵”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalArmedRebellionAndRiot

open CnLaw CnLaw.Organization

/-! ## 一、第104条第一款：组织、策划、实施武装叛乱或者武装暴乱 -/

@[legal_model] structure ArmedRebellionPlanningFacts where
  /-- 组织、策划、实施。 -/
  organizesPlansOrImplements : FactStatus
  /-- 武装叛乱或者武装暴乱。 -/
  armedRebellionOrRiot : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art104ParagraphOneElements :
    LegalModel (ArmedRebellionPlanningFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 104 "1"
       "组织、策划、实施武装叛乱或者武装暴乱的，对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑；对积极参加的，处三年以上十年以下有期徒刑；对其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "组织、策划、实施 ∧ 武装叛乱或者武装暴乱的，第104条第一款武装叛乱、暴乱罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第104条第一款的构成要件：“组织、策划、实施”“武装叛乱或者武装暴乱”的认定由外部事实或有权解释核定；首要分子、积极参加、其他参加三类人员的法定刑档次不在本模型。"
     externalFacts := ["是否组织、策划、实施，是否武装叛乱或者武装暴乱。"] },
   fun f => f.organizesPlansOrImplements.and f.armedRebellionOrRiot⟩

theorem art104_paragraph_one_elements_iff (f : ArmedRebellionPlanningFacts) :
    art104ParagraphOneElements.expected f = .established ↔
      f.organizesPlansOrImplements = .established ∧
        f.armedRebellionOrRiot = .established := by
  unfold art104ParagraphOneElements
  simp only [FactStatus.and_eq_established_iff]

theorem art104_paragraph_one_elements_negated_iff (f : ArmedRebellionPlanningFacts) :
    art104ParagraphOneElements.expected f = .negated ↔
      f.organizesPlansOrImplements = .negated ∨
        f.armedRebellionOrRiot = .negated := by
  unfold art104ParagraphOneElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art104_paragraph_one_elements_edges :
    art104ParagraphOneElements.expected ⟨.established, .established⟩ = .established ∧
    art104ParagraphOneElements.expected ⟨.negated, .established⟩ = .negated ∧
    art104ParagraphOneElements.expected ⟨.established, .negated⟩ = .negated ∧
    art104ParagraphOneElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第104条第二款：策动、胁迫、勾引、收买人员进行武装叛乱或者武装暴乱 -/

@[legal_model] structure ArmedRebellionInstigationFacts where
  /-- 策动、胁迫、勾引、收买国家机关工作人员、武装部队人员、人民警察、民兵（聚合条文明列的手段与对象）。 -/
  instigatesCoercesEnticesOrBuysPersonnel : FactStatus
  /-- 进行武装叛乱或者武装暴乱。 -/
  conductsArmedRebellionOrRiot : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art104ParagraphTwoElements :
    LegalModel (ArmedRebellionInstigationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 104 "2"
       "策动、胁迫、勾引、收买国家机关工作人员、武装部队人员、人民警察、民兵进行武装叛乱或者武装暴乱的，依照前款的规定从重处罚。"
     methods := [.literal]
     conclusion := "策动、胁迫、勾引、收买国家机关工作人员、武装部队人员、人民警察、民兵 ∧ 进行武装叛乱或者武装暴乱的，第104条第二款依照第一款的规定从重处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第104条第二款的构成要件（依照第一款的规定从重处罚）：“策动、胁迫、勾引、收买”“国家机关工作人员、武装部队人员、人民警察、民兵”“武装叛乱或者武装暴乱”的认定由外部事实或有权解释核定；从重处罚的幅度不在本模型。"
     externalFacts := ["是否策动、胁迫、勾引、收买国家机关工作人员、武装部队人员、人民警察、民兵，是否进行武装叛乱或者武装暴乱。"] },
   fun f =>
     f.instigatesCoercesEnticesOrBuysPersonnel.and f.conductsArmedRebellionOrRiot⟩

theorem art104_paragraph_two_elements_iff (f : ArmedRebellionInstigationFacts) :
    art104ParagraphTwoElements.expected f = .established ↔
      f.instigatesCoercesEnticesOrBuysPersonnel = .established ∧
        f.conductsArmedRebellionOrRiot = .established := by
  unfold art104ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff]

theorem art104_paragraph_two_elements_negated_iff (f : ArmedRebellionInstigationFacts) :
    art104ParagraphTwoElements.expected f = .negated ↔
      f.instigatesCoercesEnticesOrBuysPersonnel = .negated ∨
        f.conductsArmedRebellionOrRiot = .negated := by
  unfold art104ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art104_paragraph_two_elements_edges :
    art104ParagraphTwoElements.expected ⟨.established, .established⟩ = .established ∧
    art104ParagraphTwoElements.expected ⟨.negated, .established⟩ = .negated ∧
    art104ParagraphTwoElements.expected ⟨.established, .negated⟩ = .negated ∧
    art104ParagraphTwoElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第104条第一款三个法定刑档次的有期徒刑幅度（第45条、第99条） -/

@[legal_model] structure ArmedRebellionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art104RingleaderTierBounds :
    LegalModel (ArmedRebellionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 104 "1"
       "对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第104条第一款首要分子或者罪行重大档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑不在本模型。"
     scopeNote := "只核第104条第一款首要分子或者罪行重大档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art104_ringleader_tier_bounds_iff (f : ArmedRebellionFixedTermFacts) :
    art104RingleaderTierBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art104RingleaderTierBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art104_ringleader_tier_bounds_negated_iff (f : ArmedRebellionFixedTermFacts) :
    art104RingleaderTierBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art104RingleaderTierBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art104_ringleader_tier_bounds_edges :
    art104RingleaderTierBounds.expected ⟨119⟩ = .negated ∧
    art104RingleaderTierBounds.expected ⟨120⟩ = .established ∧
    art104RingleaderTierBounds.expected ⟨15 * 12⟩ = .established ∧
    art104RingleaderTierBounds.expected ⟨15 * 12 + 1⟩ = .negated := by
  decide

@[legal_model] def art104ActiveParticipantTierBounds :
    LegalModel (ArmedRebellionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 104 "1"
       "对积极参加的，处三年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上十年以下为闭区间 36 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第104条第一款积极参加档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第104条第一款积极参加档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art104_active_participant_tier_bounds_iff (f : ArmedRebellionFixedTermFacts) :
    art104ActiveParticipantTierBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art104ActiveParticipantTierBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art104_active_participant_tier_bounds_negated_iff (f : ArmedRebellionFixedTermFacts) :
    art104ActiveParticipantTierBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art104ActiveParticipantTierBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art104_active_participant_tier_bounds_edges :
    art104ActiveParticipantTierBounds.expected ⟨35⟩ = .negated ∧
    art104ActiveParticipantTierBounds.expected ⟨36⟩ = .established ∧
    art104ActiveParticipantTierBounds.expected ⟨120⟩ = .established ∧
    art104ActiveParticipantTierBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art104OtherParticipantTierBounds :
    LegalModel (ArmedRebellionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 104 "1"
       "对其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第104条第一款其他参加档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第104条第一款其他参加档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art104_other_participant_tier_bounds_iff (f : ArmedRebellionFixedTermFacts) :
    art104OtherParticipantTierBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art104OtherParticipantTierBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art104_other_participant_tier_bounds_negated_iff (f : ArmedRebellionFixedTermFacts) :
    art104OtherParticipantTierBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art104OtherParticipantTierBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art104_other_participant_tier_bounds_edges :
    art104OtherParticipantTierBounds.expected ⟨5⟩ = .negated ∧
    art104OtherParticipantTierBounds.expected ⟨6⟩ = .established ∧
    art104OtherParticipantTierBounds.expected ⟨36⟩ = .established ∧
    art104OtherParticipantTierBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art104ParagraphOneElements.reading.source.provision.article.base,
        art104ParagraphOneElements.reading.source.provision.paragraph),
      (art104ParagraphTwoElements.reading.source.provision.article.base,
        art104ParagraphTwoElements.reading.source.provision.paragraph),
      (art104RingleaderTierBounds.reading.source.provision.article.base,
        art104RingleaderTierBounds.reading.source.provision.paragraph),
      (art104ActiveParticipantTierBounds.reading.source.provision.article.base,
        art104ActiveParticipantTierBounds.reading.source.provision.paragraph),
      (art104OtherParticipantTierBounds.reading.source.provision.article.base,
        art104OtherParticipantTierBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(104, "1"), (104, "2"), (104, "1"), (104, "1"), (104, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条）。
example : art104RingleaderTierBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art104ActiveParticipantTierBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art104OtherParticipantTierBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalArmedRebellionAndRiot
