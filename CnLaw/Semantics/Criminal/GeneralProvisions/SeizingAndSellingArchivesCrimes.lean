import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百二十九条：抢夺、窃取国有档案罪；擅自出卖、转让国有档案罪；从一重处罚规则

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第四节：
第三百二十九条第一款：抢夺、窃取国家所有的档案的，处五年以下有期徒刑或者拘役。
第二款：违反档案法的规定，擅自出卖、转让国家所有的档案，情节严重的，处三年以下有期徒刑或者拘役。
第三款：有前两款行为，同时又构成本法规定的其他犯罪的，依照处罚较重的规定定罪处罚。

本模块按「第1款构成要件 → 第1款有期徒刑幅度 → 第2款构成要件 → 第2款有期徒刑幅度 →
第3款从一重处罚规则」核验第329条：
第1款构成要件为“抢夺国家所有的档案 ∨ 窃取国家所有的档案”；
第1款有期徒刑幅度为 6–60 个月（第45条、第99条）；
第2款构成要件为“违反档案法的规定 ∧（擅自出卖国家所有的档案 ∨ 擅自转让国家所有的档案）∧ 情节严重”；
第2款有期徒刑幅度为 6–36 个月（第45条、第99条）；
第3款为“有前两款行为之一 ∧ 同时构成本法规定的其他犯罪 → 依照处罚较重的规定定罪处罚”。

本模块不认定立法缺陷。“国家所有的档案”“抢夺”“窃取”“违反档案法的规定”“擅自出卖”“擅自转让”
“情节严重”“本法规定的其他犯罪”“处罚较重”的认定，拘役、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSeizingAndSellingArchives

open CnLaw CnLaw.Organization

/-! ## 一、第329条第1款：抢夺、窃取国有档案罪的构成要件 -/

@[legal_model] structure SeizingArchivesFacts where
  /-- 抢夺国家所有的档案。 -/
  seizesStateArchives : FactStatus
  /-- 窃取国家所有的档案。 -/
  stealsStateArchives : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art329_1Elements :
    LegalModel (SeizingArchivesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 329 "1"
       "抢夺、窃取国家所有的档案的，处五年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "抢夺国家所有的档案或者窃取国家所有的档案的，第329条第1款抢夺、窃取国有档案罪的构成要件成立；两项行为均不成立的不成立。"
     scopeNote := "只核第329条第1款的构成要件：抢夺国家所有的档案 ∨ 窃取国家所有的档案；“国家所有的档案”“抢夺”“窃取”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否抢夺国家所有的档案，是否窃取国家所有的档案。"] },
   fun f => f.seizesStateArchives.or f.stealsStateArchives⟩

theorem art329_1_elements_iff (f : SeizingArchivesFacts) :
    art329_1Elements.expected f = .established ↔
      f.seizesStateArchives = .established ∨
        f.stealsStateArchives = .established := by
  unfold art329_1Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art329_1_elements_negated_iff (f : SeizingArchivesFacts) :
    art329_1Elements.expected f = .negated ↔
      f.seizesStateArchives = .negated ∧
        f.stealsStateArchives = .negated := by
  unfold art329_1Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art329_1_elements_edges :
    art329_1Elements.expected ⟨.established, .negated⟩ = .established ∧
    art329_1Elements.expected ⟨.negated, .established⟩ = .established ∧
    art329_1Elements.expected ⟨.negated, .negated⟩ = .negated ∧
    art329_1Elements.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art329_1Elements.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第329条第1款有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure ArchivesFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art329_1FixedTermBounds :
    LegalModel (ArchivesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 329 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第329条第1款“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第329条第1款“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第329条第1款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art329_1_fixed_term_bounds_iff (f : ArchivesFixedTermFacts) :
    art329_1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art329_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art329_1_fixed_term_bounds_negated_iff (f : ArchivesFixedTermFacts) :
    art329_1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art329_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art329_1_fixed_term_bounds_edges :
    art329_1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art329_1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art329_1FixedTermBounds.expected ⟨60⟩ = .established ∧
    art329_1FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第329条第2款：擅自出卖、转让国有档案罪的构成要件 -/

@[legal_model] structure TransferringArchivesFacts where
  /-- 违反档案法的规定。 -/
  violatesArchivesLaw : FactStatus
  /-- 擅自出卖国家所有的档案。 -/
  sellsStateArchivesWithoutAuthorization : FactStatus
  /-- 擅自转让国家所有的档案。 -/
  transfersStateArchivesWithoutAuthorization : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art329_2Elements :
    LegalModel (TransferringArchivesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 329 "2"
       "违反档案法的规定，擅自出卖、转让国家所有的档案，情节严重的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "违反档案法的规定，擅自出卖或者擅自转让国家所有的档案，情节严重的，第329条第2款擅自出卖、转让国有档案罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第329条第2款的构成要件：违反档案法的规定 ∧（擅自出卖国家所有的档案 ∨ 擅自转让国家所有的档案）∧ 情节严重；“档案法的规定”“擅自出卖”“擅自转让”“国家所有的档案”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反档案法的规定，是否擅自出卖国家所有的档案，是否擅自转让国家所有的档案，是否情节严重。"] },
   fun f =>
     f.violatesArchivesLaw.and
       ((f.sellsStateArchivesWithoutAuthorization.or
           f.transfersStateArchivesWithoutAuthorization).and f.seriousCircumstances)⟩

theorem art329_2_elements_iff (f : TransferringArchivesFacts) :
    art329_2Elements.expected f = .established ↔
      f.violatesArchivesLaw = .established ∧
        (f.sellsStateArchivesWithoutAuthorization = .established ∨
          f.transfersStateArchivesWithoutAuthorization = .established) ∧
        f.seriousCircumstances = .established := by
  unfold art329_2Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art329_2_elements_negated_iff (f : TransferringArchivesFacts) :
    art329_2Elements.expected f = .negated ↔
      f.violatesArchivesLaw = .negated ∨
        (f.sellsStateArchivesWithoutAuthorization = .negated ∧
          f.transfersStateArchivesWithoutAuthorization = .negated) ∨
        f.seriousCircumstances = .negated := by
  unfold art329_2Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art329_2_elements_edges :
    art329_2Elements.expected ⟨.established, .established, .negated, .established⟩ = .established ∧
    art329_2Elements.expected ⟨.established, .negated, .established, .established⟩ = .established ∧
    art329_2Elements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art329_2Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art329_2Elements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art329_2Elements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 四、第329条第2款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] def art329_2FixedTermBounds :
    LegalModel (ArchivesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 329 "2"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第329条第2款“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第329条第2款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第329条第2款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art329_2_fixed_term_bounds_iff (f : ArchivesFixedTermFacts) :
    art329_2FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art329_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art329_2_fixed_term_bounds_negated_iff (f : ArchivesFixedTermFacts) :
    art329_2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art329_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art329_2_fixed_term_bounds_edges :
    art329_2FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art329_2FixedTermBounds.expected ⟨6⟩ = .established ∧
    art329_2FixedTermBounds.expected ⟨36⟩ = .established ∧
    art329_2FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 五、第329条第3款：有前两款行为又构成本法规定的其他犯罪的从一重处罚规则 -/

@[legal_model] structure ArchivesConcurrenceFacts where
  /-- 有第329条第1款行为。 -/
  commitsParagraphOneAct : FactStatus
  /-- 有第329条第2款行为。 -/
  commitsParagraphTwoAct : FactStatus
  /-- 同时又构成本法规定的其他犯罪。 -/
  constitutesOtherCrimeUnderThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art329_3HeavierPunishmentRule :
    LegalModel (ArchivesConcurrenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 329 "3"
       "有前两款行为，同时又构成本法规定的其他犯罪的，依照处罚较重的规定定罪处罚。"
     methods := [.literal]
     conclusion := "有第329条第1款行为或者第2款行为，同时又构成本法规定的其他犯罪的，第329条第3款从一重处罚规则成立，依照处罚较重的规定定罪处罚；前两款行为均不成立或者不同时构成本法规定的其他犯罪的不成立。"
     scopeNote := "只核第329条第3款从一重处罚规则的适用条件：（有第1款行为 ∨ 有第2款行为）∧ 同时又构成本法规定的其他犯罪；“本法规定的其他犯罪”“处罚较重”的认定与较重刑罚的具体比较由外部规范或事实核定。"
     externalFacts := ["是否有第329条第1款行为，是否有第329条第2款行为，是否同时又构成本法规定的其他犯罪。"] },
   fun f =>
     (f.commitsParagraphOneAct.or f.commitsParagraphTwoAct).and
       f.constitutesOtherCrimeUnderThisLaw⟩

theorem art329_3_heavier_punishment_rule_iff (f : ArchivesConcurrenceFacts) :
    art329_3HeavierPunishmentRule.expected f = .established ↔
      (f.commitsParagraphOneAct = .established ∨
          f.commitsParagraphTwoAct = .established) ∧
        f.constitutesOtherCrimeUnderThisLaw = .established := by
  unfold art329_3HeavierPunishmentRule
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art329_3_heavier_punishment_rule_negated_iff (f : ArchivesConcurrenceFacts) :
    art329_3HeavierPunishmentRule.expected f = .negated ↔
      (f.commitsParagraphOneAct = .negated ∧
          f.commitsParagraphTwoAct = .negated) ∨
        f.constitutesOtherCrimeUnderThisLaw = .negated := by
  unfold art329_3HeavierPunishmentRule
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art329_3_heavier_punishment_rule_edges :
    art329_3HeavierPunishmentRule.expected ⟨.established, .negated, .established⟩ = .established ∧
    art329_3HeavierPunishmentRule.expected ⟨.negated, .established, .established⟩ = .established ∧
    art329_3HeavierPunishmentRule.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art329_3HeavierPunishmentRule.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art329_3HeavierPunishmentRule.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art329_3HeavierPunishmentRule.expected ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art329_1Elements.reading.source.provision.article.base,
        art329_1Elements.reading.source.provision.paragraph),
      (art329_1FixedTermBounds.reading.source.provision.article.base,
        art329_1FixedTermBounds.reading.source.provision.paragraph),
      (art329_2Elements.reading.source.provision.article.base,
        art329_2Elements.reading.source.provision.paragraph),
      (art329_2FixedTermBounds.reading.source.provision.article.base,
        art329_2FixedTermBounds.reading.source.provision.paragraph),
      (art329_3HeavierPunishmentRule.reading.source.provision.article.base,
        art329_3HeavierPunishmentRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(329, "1"), (329, "1"), (329, "2"), (329, "2"), (329, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art329_1FixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art329_2FixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalSeizingAndSellingArchives
