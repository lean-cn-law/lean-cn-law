import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百二十三条：串通投标罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第八节
扰乱市场秩序罪：
第二百二十三条：投标人相互串通投标报价，损害招标人或者其他投标人利益，情节严重的，处
三年以下有期徒刑或者拘役，并处或者单处罚金。

投标人与招标人串通投标，损害国家、集体、公民的合法利益的，依照前款的规定处罚。

本模块核验第223条：第1款构成要件（投标人 ∧ 相互串通投标报价 ∧ 损害招标人或者其他投标人
利益 ∧ 情节严重）、第2款构成要件（投标人 ∧ 与招标人串通投标 ∧ 损害国家、集体、公民的合法
利益；第2款未写明“情节严重”，不擅自添加该前提）、两款依第1款规定处罚的适用判定
（第1款成立 ∨ 第2款成立）、三年以下有期徒刑幅度（6–36 个月，第45条、第99条）。

本模块不认定立法缺陷。“投标人”“相互串通投标报价”“损害招标人或者其他投标人利益”
“情节严重”“与招标人串通投标”“损害国家、集体、公民的合法利益”的认定，拘役、罚金数额
的裁量、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalBidRigging

open CnLaw CnLaw.Organization

/-! ## 一、第223条第1款：投标人相互串通投标报价的构成要件 -/

@[legal_model] structure Art223Para1Facts where
  /-- 投标人。 -/
  isBidder : FactStatus
  /-- 相互串通投标报价。 -/
  colludesOnBidPrice : FactStatus
  /-- 损害招标人或者其他投标人利益。 -/
  harmsTendererOrBidderInterest : FactStatus
  /-- 情节严重。 -/
  circumstancesSerious : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art223Para1Elements :
    LegalModel (Art223Para1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 223 "1"
       "投标人相互串通投标报价，损害招标人或者其他投标人利益，情节严重的"
     methods := [.literal]
     conclusion := "投标人相互串通投标报价，损害招标人或者其他投标人利益，情节严重的，第223条第1款串通投标罪构成要件成立；投标人主体、相互串通投标报价、损害招标人或者其他投标人利益或情节严重任一要件不成立的不成立。"
     scopeNote := "只核第223条第1款构成要件：投标人 ∧ 相互串通投标报价 ∧ 损害招标人或者其他投标人利益 ∧ 情节严重；“投标人”“相互串通投标报价”“损害招标人或者其他投标人利益”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为投标人，是否相互串通投标报价，是否损害招标人或者其他投标人利益，是否情节严重。"] },
   fun f => f.isBidder.and
     (f.colludesOnBidPrice.and
       (f.harmsTendererOrBidderInterest.and f.circumstancesSerious))⟩

theorem art223_para1_elements_iff (f : Art223Para1Facts) :
    art223Para1Elements.expected f = .established ↔
      f.isBidder = .established ∧ f.colludesOnBidPrice = .established ∧
        f.harmsTendererOrBidderInterest = .established ∧
          f.circumstancesSerious = .established := by
  unfold art223Para1Elements
  simp only [FactStatus.and_eq_established_iff] <;> grind

theorem art223_para1_elements_negated_iff (f : Art223Para1Facts) :
    art223Para1Elements.expected f = .negated ↔
      f.isBidder = .negated ∨ f.colludesOnBidPrice = .negated ∨
        f.harmsTendererOrBidderInterest = .negated ∨
          f.circumstancesSerious = .negated := by
  unfold art223Para1Elements
  simp only [FactStatus.and_eq_negated_iff] <;> grind

theorem art223_para1_elements_edges :
    art223Para1Elements.expected ⟨.established, .established, .established,
        .established⟩ = .established ∧
    art223Para1Elements.expected ⟨.negated, .established, .established, .established⟩ =
        .negated ∧
    art223Para1Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .negated ∧
    art223Para1Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .negated ∧
    art223Para1Elements.expected ⟨.established, .established, .established, .negated⟩ =
        .negated ∧
    art223Para1Elements.expected ⟨.undetermined, .established, .established, .established⟩ =
        .undetermined ∧
    art223Para1Elements.expected ⟨.established, .established, .established, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第223条第2款：投标人与招标人串通投标的构成要件（未写明“情节严重”） -/

@[legal_model] structure Art223Para2Facts where
  /-- 投标人。 -/
  isBidder : FactStatus
  /-- 与招标人串通投标。 -/
  colludesWithTenderer : FactStatus
  /-- 损害国家、集体、公民的合法利益。 -/
  harmsStateCollectiveCitizenInterest : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art223Para2Elements :
    LegalModel (Art223Para2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 223 "2"
       "投标人与招标人串通投标，损害国家、集体、公民的合法利益的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "投标人与招标人串通投标，损害国家、集体、公民的合法利益的，第223条第2款情形成立，依照第1款的规定处罚；投标人主体、与招标人串通投标或损害国家、集体、公民的合法利益任一要件不成立的不成立。"
     scopeNote := "只核第223条第2款构成要件：投标人 ∧ 与招标人串通投标 ∧ 损害国家、集体、公民的合法利益；第2款条文未写明“情节严重”，不擅自添加该前提；“投标人”“与招标人串通投标”“损害国家、集体、公民的合法利益”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为投标人，是否与招标人串通投标，是否损害国家、集体、公民的合法利益。"] },
   fun f => f.isBidder.and
     (f.colludesWithTenderer.and f.harmsStateCollectiveCitizenInterest)⟩

theorem art223_para2_elements_iff (f : Art223Para2Facts) :
    art223Para2Elements.expected f = .established ↔
      f.isBidder = .established ∧ f.colludesWithTenderer = .established ∧
        f.harmsStateCollectiveCitizenInterest = .established := by
  unfold art223Para2Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art223_para2_elements_negated_iff (f : Art223Para2Facts) :
    art223Para2Elements.expected f = .negated ↔
      f.isBidder = .negated ∨ f.colludesWithTenderer = .negated ∨
        f.harmsStateCollectiveCitizenInterest = .negated := by
  unfold art223Para2Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art223_para2_elements_edges :
    art223Para2Elements.expected ⟨.established, .established, .established⟩ =
        .established ∧
    art223Para2Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art223Para2Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art223Para2Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art223Para2Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art223Para2Elements.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第223条依第1款规定处罚的适用判定：第1款或第2款情形成立 -/

@[legal_model] structure Art223PenaltyApplicationFacts where
  /-- 第223条第1款构成要件成立。 -/
  para1Established : FactStatus
  /-- 第223条第2款构成要件成立。 -/
  para2Established : FactStatus
  deriving DecidableEq, Repr

/-- 第223条处罚适用判定：第1款构成要件成立或第2款构成要件成立时，依第1款规定处三年以下
有期徒刑或者拘役，并处或者单处罚金。两情形按三值强 Kleene 析取判断。 -/
@[legal_model] def art223PenaltyApplication :
    LegalModel (Art223PenaltyApplicationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 223 "2"
       "依照前款的规定处罚"
     methods := [.literal, .systematic]
     conclusion := "第223条第1款构成要件成立或第2款构成要件成立（三值强 Kleene 析取）的，依第1款的规定处罚（处三年以下有期徒刑或者拘役，并处或者单处罚金）；两款均不成立的不适用。"
     scopeNote := "只核第223条两款情形的处罚适用判定（第1款 ∨ 第2款的三值析取）；罚金数额、拘役与宣告刑裁量不在本模型。"
     externalFacts := ["第223条第1款构成要件是否成立，第223条第2款构成要件是否成立。"] },
   fun f => f.para1Established.or f.para2Established⟩

theorem art223_penalty_application_iff (f : Art223PenaltyApplicationFacts) :
    art223PenaltyApplication.expected f = .established ↔
      f.para1Established = .established ∨ f.para2Established = .established := by
  unfold art223PenaltyApplication
  simp only [FactStatus.or_eq_established_iff]

theorem art223_penalty_application_negated_iff (f : Art223PenaltyApplicationFacts) :
    art223PenaltyApplication.expected f = .negated ↔
      f.para1Established = .negated ∧ f.para2Established = .negated := by
  unfold art223PenaltyApplication
  simp only [FactStatus.or_eq_negated_iff]

theorem art223_penalty_application_edges :
    art223PenaltyApplication.expected ⟨.established, .negated⟩ = .established ∧
    art223PenaltyApplication.expected ⟨.negated, .established⟩ = .established ∧
    art223PenaltyApplication.expected ⟨.established, .established⟩ = .established ∧
    art223PenaltyApplication.expected ⟨.negated, .negated⟩ = .negated ∧
    art223PenaltyApplication.expected ⟨.established, .undetermined⟩ = .established ∧
    art223PenaltyApplication.expected ⟨.undetermined, .established⟩ = .established ∧
    art223PenaltyApplication.expected ⟨.negated, .undetermined⟩ = .undetermined ∧
    art223PenaltyApplication.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art223PenaltyApplication.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 四、第223条有期徒刑幅度：三年以下有期徒刑或者拘役（第45条、第99条） -/

@[legal_model] structure Art223FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art223FixedTermBounds :
    LegalModel (Art223FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 223 "1"
       "处三年以下有期徒刑或者拘役，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第223条“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第223条“处三年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第223条有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art223_fixed_term_bounds_iff (f : Art223FixedTermFacts) :
    art223FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art223FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art223_fixed_term_bounds_negated_iff (f : Art223FixedTermFacts) :
    art223FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art223FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art223_fixed_term_bounds_edges :
    art223FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art223FixedTermBounds.expected ⟨6⟩ = .established ∧
    art223FixedTermBounds.expected ⟨36⟩ = .established ∧
    art223FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art223Para1Elements.reading.source.provision.article.base,
        art223Para1Elements.reading.source.provision.paragraph),
      (art223Para2Elements.reading.source.provision.article.base,
        art223Para2Elements.reading.source.provision.paragraph),
      (art223PenaltyApplication.reading.source.provision.article.base,
        art223PenaltyApplication.reading.source.provision.paragraph),
      (art223FixedTermBounds.reading.source.provision.article.base,
        art223FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(223, "1"), (223, "2"), (223, "2"), (223, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art223FixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalBidRigging
