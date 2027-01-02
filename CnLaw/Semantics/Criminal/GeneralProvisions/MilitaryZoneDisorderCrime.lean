import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百七十一条：聚众冲击军事禁区罪、聚众扰乱军事管理区秩序罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第七章（危害国防利益罪）第三百七十一条（两款）：

第一款：聚众冲击军事禁区，严重扰乱军事禁区秩序的，对首要分子，处五年以上十年以下有期徒刑；对其他积极参加的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。
第二款：聚众扰乱军事管理区秩序，情节严重，致使军事管理区工作无法进行，造成严重损失的，对首要分子，处三年以上七年以下有期徒刑；对其他积极参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。

本模块按「构成要件 → 首要分子/其他积极参加者的有期徒刑幅度」分别核验第371条两款：
第1款构成要件为“聚众冲击军事禁区 ∧ 严重扰乱军事禁区秩序”；
第2款构成要件为“聚众扰乱军事管理区秩序 ∧ 情节严重 ∧ 致使军事管理区工作无法进行 ∧ 造成严重损失”；
有期徒刑幅度依第45条与第99条核定（五年以上十年以下 = 60 至 120 个月；五年以下 = 6 至 60 个月；
三年以上七年以下 = 36 至 84 个月；三年以下 = 6 至 36 个月）。拘役、管制与剥夺政治权利不在本模型。

本模块不认定立法缺陷。“军事禁区”“军事管理区”“首要分子”“其他积极参加的”“情节严重”“严重损失”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalMilitaryZoneDisorder

open CnLaw CnLaw.Organization

/-! ## 一、第371条第1款：聚众冲击军事禁区罪的构成要件 -/

@[legal_model] structure MilitaryRestrictedZoneAssaultFacts where
  /-- 聚众冲击军事禁区。 -/
  assemblesCrowdToAssaultMilitaryRestrictedZone : FactStatus
  /-- 严重扰乱军事禁区秩序。 -/
  seriouslyDisturbsMilitaryRestrictedZoneOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art371Para1Elements :
    LegalModel (MilitaryRestrictedZoneAssaultFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 371 "1"
       "聚众冲击军事禁区，严重扰乱军事禁区秩序的，对首要分子，处五年以上十年以下有期徒刑；对其他积极参加的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "聚众冲击军事禁区 ∧ 严重扰乱军事禁区秩序的，第371条第1款聚众冲击军事禁区罪的构成要件成立（对首要分子与其他积极参加者均为同一构成要件）；二要件之一不成立的不成立。"
     scopeNote := "只核第371条第1款的构成要件：“军事禁区”“聚众冲击”“严重扰乱军事禁区秩序”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否聚众冲击军事禁区，是否严重扰乱军事禁区秩序。"] },
   fun f =>
     f.assemblesCrowdToAssaultMilitaryRestrictedZone.and
       f.seriouslyDisturbsMilitaryRestrictedZoneOrder⟩

theorem art371_para1_elements_iff (f : MilitaryRestrictedZoneAssaultFacts) :
    art371Para1Elements.expected f = .established ↔
      f.assemblesCrowdToAssaultMilitaryRestrictedZone = .established ∧
        f.seriouslyDisturbsMilitaryRestrictedZoneOrder = .established := by
  unfold art371Para1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art371_para1_elements_negated_iff (f : MilitaryRestrictedZoneAssaultFacts) :
    art371Para1Elements.expected f = .negated ↔
      f.assemblesCrowdToAssaultMilitaryRestrictedZone = .negated ∨
        f.seriouslyDisturbsMilitaryRestrictedZoneOrder = .negated := by
  unfold art371Para1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art371_para1_elements_edges :
    art371Para1Elements.expected ⟨.established, .established⟩ = .established ∧
    art371Para1Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art371Para1Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art371Para1Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第371条第1款有期徒刑幅度：首要分子 60–120 月、其他积极参加者 6–60 月（第45条、第99条） -/

@[legal_model] structure MilitaryRestrictedZoneFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art371Para1PrincipalFixedTermBounds :
    LegalModel (MilitaryRestrictedZoneFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 371 "1"
       "对首要分子，处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第371条第1款对首要分子“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第371条第1款首要分子有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；首要分子的认定由外部事实或有权解释核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art371_para1_principal_fixed_term_bounds_iff
    (f : MilitaryRestrictedZoneFixedTermFacts) :
    art371Para1PrincipalFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art371Para1PrincipalFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art371_para1_principal_fixed_term_bounds_negated_iff
    (f : MilitaryRestrictedZoneFixedTermFacts) :
    art371Para1PrincipalFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art371Para1PrincipalFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art371_para1_principal_fixed_term_bounds_edges :
    art371Para1PrincipalFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art371Para1PrincipalFixedTermBounds.expected ⟨60⟩ = .established ∧
    art371Para1PrincipalFixedTermBounds.expected ⟨120⟩ = .established ∧
    art371Para1PrincipalFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art371Para1ActiveParticipantFixedTermBounds :
    LegalModel (MilitaryRestrictedZoneFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 371 "1"
       "对其他积极参加的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，其他积极参加者五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第371条第1款对其他积极参加者“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第371条第1款其他积极参加者有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；“其他积极参加的”的认定由外部事实或有权解释核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art371_para1_active_fixed_term_bounds_iff
    (f : MilitaryRestrictedZoneFixedTermFacts) :
    art371Para1ActiveParticipantFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art371Para1ActiveParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art371_para1_active_fixed_term_bounds_negated_iff
    (f : MilitaryRestrictedZoneFixedTermFacts) :
    art371Para1ActiveParticipantFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art371Para1ActiveParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art371_para1_active_fixed_term_bounds_edges :
    art371Para1ActiveParticipantFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art371Para1ActiveParticipantFixedTermBounds.expected ⟨6⟩ = .established ∧
    art371Para1ActiveParticipantFixedTermBounds.expected ⟨60⟩ = .established ∧
    art371Para1ActiveParticipantFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第371条第2款：聚众扰乱军事管理区秩序罪的构成要件 -/

@[legal_model] structure MilitaryAdministrativeZoneDisturbanceFacts where
  /-- 聚众扰乱军事管理区秩序。 -/
  assemblesCrowdToDisturbMilitaryAdministrativeZoneOrder : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 致使军事管理区工作无法进行。 -/
  makesMilitaryAdministrativeZoneWorkImpossible : FactStatus
  /-- 造成严重损失。 -/
  causesSeriousLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art371Para2Elements :
    LegalModel (MilitaryAdministrativeZoneDisturbanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 371 "2"
       "聚众扰乱军事管理区秩序，情节严重，致使军事管理区工作无法进行，造成严重损失的，对首要分子，处三年以上七年以下有期徒刑；对其他积极参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "聚众扰乱军事管理区秩序 ∧ 情节严重 ∧ 致使军事管理区工作无法进行 ∧ 造成严重损失的，第371条第2款聚众扰乱军事管理区秩序罪的构成要件成立（对首要分子与其他积极参加者均为同一构成要件）；四要件之一不成立的不成立。"
     scopeNote := "只核第371条第2款的构成要件：“军事管理区”“情节严重”“军事管理区工作无法进行”“严重损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否聚众扰乱军事管理区秩序，是否情节严重，是否致使军事管理区工作无法进行，是否造成严重损失。"] },
   fun f =>
     ((f.assemblesCrowdToDisturbMilitaryAdministrativeZoneOrder.and f.seriousCircumstances).and
       f.makesMilitaryAdministrativeZoneWorkImpossible).and f.causesSeriousLoss⟩

theorem art371_para2_elements_iff (f : MilitaryAdministrativeZoneDisturbanceFacts) :
    art371Para2Elements.expected f = .established ↔
      (f.assemblesCrowdToDisturbMilitaryAdministrativeZoneOrder = .established ∧
        f.seriousCircumstances = .established ∧
          f.makesMilitaryAdministrativeZoneWorkImpossible = .established ∧
            f.causesSeriousLoss = .established) := by
  unfold art371Para2Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art371_para2_elements_negated_iff (f : MilitaryAdministrativeZoneDisturbanceFacts) :
    art371Para2Elements.expected f = .negated ↔
      (f.assemblesCrowdToDisturbMilitaryAdministrativeZoneOrder = .negated ∨
        f.seriousCircumstances = .negated ∨
          f.makesMilitaryAdministrativeZoneWorkImpossible = .negated ∨
            f.causesSeriousLoss = .negated) := by
  unfold art371Para2Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art371_para2_elements_edges :
    art371Para2Elements.expected ⟨.established, .established, .established, .established⟩ =
        .established ∧
    art371Para2Elements.expected ⟨.negated, .established, .established, .established⟩ =
        .negated ∧
    art371Para2Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .negated ∧
    art371Para2Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .negated ∧
    art371Para2Elements.expected ⟨.established, .established, .established, .negated⟩ =
        .negated ∧
    art371Para2Elements.expected ⟨.undetermined, .established, .established, .established⟩ =
        .undetermined ∧
    art371Para2Elements.expected ⟨.established, .established, .undetermined, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 四、第371条第2款有期徒刑幅度：首要分子 36–84 月、其他积极参加者 6–36 月（第45条、第99条） -/

@[legal_model] structure MilitaryAdministrativeZoneFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art371Para2PrincipalFixedTermBounds :
    LegalModel (MilitaryAdministrativeZoneFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 371 "2"
       "对首要分子，处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上七年以下为闭区间 36 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第371条第2款对首要分子“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第371条第2款首要分子有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；首要分子的认定由外部事实或有权解释核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art371_para2_principal_fixed_term_bounds_iff
    (f : MilitaryAdministrativeZoneFixedTermFacts) :
    art371Para2PrincipalFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art371Para2PrincipalFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art371_para2_principal_fixed_term_bounds_negated_iff
    (f : MilitaryAdministrativeZoneFixedTermFacts) :
    art371Para2PrincipalFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art371Para2PrincipalFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art371_para2_principal_fixed_term_bounds_edges :
    art371Para2PrincipalFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art371Para2PrincipalFixedTermBounds.expected ⟨36⟩ = .established ∧
    art371Para2PrincipalFixedTermBounds.expected ⟨84⟩ = .established ∧
    art371Para2PrincipalFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art371Para2ActiveParticipantFixedTermBounds :
    LegalModel (MilitaryAdministrativeZoneFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 371 "2"
       "对其他积极参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，其他积极参加者三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第371条第2款对其他积极参加者“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第371条第2款其他积极参加者有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；“其他积极参加的”的认定由外部事实或有权解释核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art371_para2_active_fixed_term_bounds_iff
    (f : MilitaryAdministrativeZoneFixedTermFacts) :
    art371Para2ActiveParticipantFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art371Para2ActiveParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art371_para2_active_fixed_term_bounds_negated_iff
    (f : MilitaryAdministrativeZoneFixedTermFacts) :
    art371Para2ActiveParticipantFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art371Para2ActiveParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art371_para2_active_fixed_term_bounds_edges :
    art371Para2ActiveParticipantFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art371Para2ActiveParticipantFixedTermBounds.expected ⟨6⟩ = .established ∧
    art371Para2ActiveParticipantFixedTermBounds.expected ⟨36⟩ = .established ∧
    art371Para2ActiveParticipantFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art371Para1Elements.reading.source.provision.article.base,
        art371Para1Elements.reading.source.provision.paragraph),
      (art371Para1PrincipalFixedTermBounds.reading.source.provision.article.base,
        art371Para1PrincipalFixedTermBounds.reading.source.provision.paragraph),
      (art371Para1ActiveParticipantFixedTermBounds.reading.source.provision.article.base,
        art371Para1ActiveParticipantFixedTermBounds.reading.source.provision.paragraph),
      (art371Para2Elements.reading.source.provision.article.base,
        art371Para2Elements.reading.source.provision.paragraph),
      (art371Para2PrincipalFixedTermBounds.reading.source.provision.article.base,
        art371Para2PrincipalFixedTermBounds.reading.source.provision.paragraph),
      (art371Para2ActiveParticipantFixedTermBounds.reading.source.provision.article.base,
        art371Para2ActiveParticipantFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(371, "1"), (371, "1"), (371, "1"), (371, "2"), (371, "2"), (371, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art371Para1PrincipalFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art371Para1ActiveParticipantFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art371Para2PrincipalFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art371Para2ActiveParticipantFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalMilitaryZoneDisorder
