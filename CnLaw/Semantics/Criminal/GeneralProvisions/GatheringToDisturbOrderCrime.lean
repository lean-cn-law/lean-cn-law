import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百九十条：聚众扰乱社会秩序、聚众冲击国家机关等罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第二百九十条（四款）：

第一款：聚众扰乱社会秩序，情节严重，致使工作、生产、营业和教学、科研、医疗无法进行，造成严重损失的，对首要分子，处三年以上七年以下有期徒刑；对其他积极参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。
第二款：聚众冲击国家机关，致使国家机关工作无法进行，造成严重损失的，对首要分子，处五年以上十年以下有期徒刑；对其他积极参加的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。
第三款：多次扰乱国家机关工作秩序，经行政处罚后仍不改正，造成严重后果的，处三年以下有期徒刑、拘役或者管制。
第四款：多次组织、资助他人非法聚集，扰乱社会秩序，情节严重的，依照前款的规定处罚。

本模块按「构成要件 → 有期徒刑幅度」核验第290条四款：
第1款与第2款区分首要分子与其他积极参加者的不同法定刑幅度；
第3款与第4款依前款处三年以下有期徒刑、拘役或者管制；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月；
五年以下 = 6 至 60 个月；五年以上十年以下 = 60 至 120 个月）。
拘役、管制、剥夺政治权利不在本模型。

本模块不认定立法缺陷。“首要分子”“其他积极参加的”“情节严重”“多次”“非法聚集”“严重损失”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalGatheringToDisturbOrder

open CnLaw CnLaw.Organization

/-! ## 一、第290条第1款：聚众扰乱社会秩序罪的构成要件 -/

@[legal_model] structure SocialOrderDisturbanceFacts where
  /-- 聚众扰乱社会秩序。 -/
  assemblesCrowdToDisturbSocialOrder : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 致使工作、生产、营业和教学、科研、医疗无法进行。 -/
  makesWorkProductionBusinessTeachingResearchOrMedicalCareImpossible : FactStatus
  /-- 造成严重损失。 -/
  causesSeriousLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art290Para1Elements :
    LegalModel (SocialOrderDisturbanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "1"
       "聚众扰乱社会秩序，情节严重，致使工作、生产、营业和教学、科研、医疗无法进行，造成严重损失的，对首要分子，处三年以上七年以下有期徒刑；对其他积极参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "聚众扰乱社会秩序 ∧ 情节严重 ∧ 致使工作、生产、营业和教学、科研、医疗无法进行 ∧ 造成严重损失的，第290条第1款聚众扰乱社会秩序罪的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第290条第1款的构成要件（对首要分子与其他积极参加者均为同一构成要件）：“聚众”“情节严重”“无法进行”“严重损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否聚众扰乱社会秩序，是否情节严重，是否致使上述活动无法进行，是否造成严重损失。"] },
   fun f =>
     ((f.assemblesCrowdToDisturbSocialOrder.and f.seriousCircumstances).and
       f.makesWorkProductionBusinessTeachingResearchOrMedicalCareImpossible).and
       f.causesSeriousLoss⟩

theorem art290_para1_elements_iff (f : SocialOrderDisturbanceFacts) :
    art290Para1Elements.expected f = .established ↔
      (f.assemblesCrowdToDisturbSocialOrder = .established ∧
        f.seriousCircumstances = .established ∧
          f.makesWorkProductionBusinessTeachingResearchOrMedicalCareImpossible = .established ∧
            f.causesSeriousLoss = .established) := by
  unfold art290Para1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art290_para1_elements_negated_iff (f : SocialOrderDisturbanceFacts) :
    art290Para1Elements.expected f = .negated ↔
      (f.assemblesCrowdToDisturbSocialOrder = .negated ∨
        f.seriousCircumstances = .negated ∨
          f.makesWorkProductionBusinessTeachingResearchOrMedicalCareImpossible = .negated ∨
            f.causesSeriousLoss = .negated) := by
  unfold art290Para1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art290_para1_elements_edges :
    art290Para1Elements.expected ⟨.established, .established, .established, .established⟩ =
        .established ∧
    art290Para1Elements.expected ⟨.negated, .established, .established, .established⟩ =
        .negated ∧
    art290Para1Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .negated ∧
    art290Para1Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .negated ∧
    art290Para1Elements.expected ⟨.established, .established, .established, .negated⟩ =
        .negated ∧
    art290Para1Elements.expected ⟨.undetermined, .established, .established, .established⟩ =
        .undetermined ∧
    art290Para1Elements.expected ⟨.established, .established, .undetermined, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第290条第1款有期徒刑幅度：首要分子 36–84 月、其他积极参加者 6–36 月（第45条、第99条） -/

@[legal_model] structure SocialOrderDisturbanceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art290Para1PrincipalFixedTermBounds :
    LegalModel (SocialOrderDisturbanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "1"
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
     conclusion := "第290条第1款对首要分子“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第290条第1款首要分子有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；首要分子的认定由外部事实或有权解释核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art290_para1_principal_fixed_term_bounds_iff
    (f : SocialOrderDisturbanceFixedTermFacts) :
    art290Para1PrincipalFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art290Para1PrincipalFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art290_para1_principal_fixed_term_bounds_negated_iff
    (f : SocialOrderDisturbanceFixedTermFacts) :
    art290Para1PrincipalFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art290Para1PrincipalFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art290_para1_principal_fixed_term_bounds_edges :
    art290Para1PrincipalFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art290Para1PrincipalFixedTermBounds.expected ⟨36⟩ = .established ∧
    art290Para1PrincipalFixedTermBounds.expected ⟨84⟩ = .established ∧
    art290Para1PrincipalFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art290Para1ActiveParticipantFixedTermBounds :
    LegalModel (SocialOrderDisturbanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "1"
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
     conclusion := "第290条第1款对其他积极参加者“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第290条第1款其他积极参加者有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；“其他积极参加的”的认定由外部事实或有权解释核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art290_para1_active_fixed_term_bounds_iff
    (f : SocialOrderDisturbanceFixedTermFacts) :
    art290Para1ActiveParticipantFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art290Para1ActiveParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art290_para1_active_fixed_term_bounds_negated_iff
    (f : SocialOrderDisturbanceFixedTermFacts) :
    art290Para1ActiveParticipantFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art290Para1ActiveParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art290_para1_active_fixed_term_bounds_edges :
    art290Para1ActiveParticipantFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art290Para1ActiveParticipantFixedTermBounds.expected ⟨6⟩ = .established ∧
    art290Para1ActiveParticipantFixedTermBounds.expected ⟨36⟩ = .established ∧
    art290Para1ActiveParticipantFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第290条第2款：聚众冲击国家机关罪的构成要件 -/

@[legal_model] structure StateOrganAssaultFacts where
  /-- 聚众冲击国家机关。 -/
  assemblesCrowdToAssaultStateOrgan : FactStatus
  /-- 致使国家机关工作无法进行。 -/
  makesStateOrganWorkImpossible : FactStatus
  /-- 造成严重损失。 -/
  causesSeriousLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art290Para2Elements :
    LegalModel (StateOrganAssaultFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "2"
       "聚众冲击国家机关，致使国家机关工作无法进行，造成严重损失的，对首要分子，处五年以上十年以下有期徒刑；对其他积极参加的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "聚众冲击国家机关 ∧ 致使国家机关工作无法进行 ∧ 造成严重损失的，第290条第2款聚众冲击国家机关罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第290条第2款的构成要件（对首要分子与其他积极参加者均为同一构成要件）：“聚众冲击”“国家机关工作无法进行”“严重损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否聚众冲击国家机关，是否致使国家机关工作无法进行，是否造成严重损失。"] },
   fun f =>
     (f.assemblesCrowdToAssaultStateOrgan.and f.makesStateOrganWorkImpossible).and
       f.causesSeriousLoss⟩

theorem art290_para2_elements_iff (f : StateOrganAssaultFacts) :
    art290Para2Elements.expected f = .established ↔
      (f.assemblesCrowdToAssaultStateOrgan = .established ∧
        f.makesStateOrganWorkImpossible = .established ∧
          f.causesSeriousLoss = .established) := by
  unfold art290Para2Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art290_para2_elements_negated_iff (f : StateOrganAssaultFacts) :
    art290Para2Elements.expected f = .negated ↔
      (f.assemblesCrowdToAssaultStateOrgan = .negated ∨
        f.makesStateOrganWorkImpossible = .negated ∨
          f.causesSeriousLoss = .negated) := by
  unfold art290Para2Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art290_para2_elements_edges :
    art290Para2Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art290Para2Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art290Para2Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art290Para2Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art290Para2Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art290Para2Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 四、第290条第2款有期徒刑幅度：首要分子 60–120 月、其他积极参加者 6–60 月（第45条、第99条） -/

@[legal_model] structure StateOrganAssaultFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art290Para2PrincipalFixedTermBounds :
    LegalModel (StateOrganAssaultFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "2"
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
     conclusion := "第290条第2款对首要分子“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第290条第2款首要分子有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；首要分子的认定由外部事实或有权解释核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art290_para2_principal_fixed_term_bounds_iff
    (f : StateOrganAssaultFixedTermFacts) :
    art290Para2PrincipalFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art290Para2PrincipalFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art290_para2_principal_fixed_term_bounds_negated_iff
    (f : StateOrganAssaultFixedTermFacts) :
    art290Para2PrincipalFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art290Para2PrincipalFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art290_para2_principal_fixed_term_bounds_edges :
    art290Para2PrincipalFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art290Para2PrincipalFixedTermBounds.expected ⟨60⟩ = .established ∧
    art290Para2PrincipalFixedTermBounds.expected ⟨120⟩ = .established ∧
    art290Para2PrincipalFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art290Para2ActiveParticipantFixedTermBounds :
    LegalModel (StateOrganAssaultFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "2"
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
     conclusion := "第290条第2款对其他积极参加者“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第290条第2款其他积极参加者有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；“其他积极参加的”的认定由外部事实或有权解释核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art290_para2_active_fixed_term_bounds_iff
    (f : StateOrganAssaultFixedTermFacts) :
    art290Para2ActiveParticipantFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art290Para2ActiveParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art290_para2_active_fixed_term_bounds_negated_iff
    (f : StateOrganAssaultFixedTermFacts) :
    art290Para2ActiveParticipantFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art290Para2ActiveParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art290_para2_active_fixed_term_bounds_edges :
    art290Para2ActiveParticipantFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art290Para2ActiveParticipantFixedTermBounds.expected ⟨6⟩ = .established ∧
    art290Para2ActiveParticipantFixedTermBounds.expected ⟨60⟩ = .established ∧
    art290Para2ActiveParticipantFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 五、第290条第3款：多次扰乱国家机关工作秩序罪的构成要件 -/

@[legal_model] structure StateOrganWorkOrderDisturbanceFacts where
  /-- 多次扰乱国家机关工作秩序。 -/
  repeatedlyDisturbsStateOrganWorkOrder : FactStatus
  /-- 经行政处罚后仍不改正。 -/
  failsToCorrectAfterAdministrativePunishment : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art290Para3Elements :
    LegalModel (StateOrganWorkOrderDisturbanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "3"
       "多次扰乱国家机关工作秩序，经行政处罚后仍不改正，造成严重后果的，处三年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "多次扰乱国家机关工作秩序 ∧ 经行政处罚后仍不改正 ∧ 造成严重后果的，第290条第3款扰乱国家机关工作秩序罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第290条第3款的构成要件：“多次”“经行政处罚后仍不改正”“严重后果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否多次扰乱国家机关工作秩序，是否经行政处罚后仍不改正，是否造成严重后果。"] },
   fun f =>
     (f.repeatedlyDisturbsStateOrganWorkOrder.and
       f.failsToCorrectAfterAdministrativePunishment).and f.causesSeriousConsequences⟩

theorem art290_para3_elements_iff (f : StateOrganWorkOrderDisturbanceFacts) :
    art290Para3Elements.expected f = .established ↔
      (f.repeatedlyDisturbsStateOrganWorkOrder = .established ∧
        f.failsToCorrectAfterAdministrativePunishment = .established ∧
          f.causesSeriousConsequences = .established) := by
  unfold art290Para3Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art290_para3_elements_negated_iff (f : StateOrganWorkOrderDisturbanceFacts) :
    art290Para3Elements.expected f = .negated ↔
      (f.repeatedlyDisturbsStateOrganWorkOrder = .negated ∨
        f.failsToCorrectAfterAdministrativePunishment = .negated ∨
          f.causesSeriousConsequences = .negated) := by
  unfold art290Para3Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art290_para3_elements_edges :
    art290Para3Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art290Para3Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art290Para3Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art290Para3Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art290Para3Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art290Para3Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 六、第290条第3款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure StateOrganWorkOrderDisturbanceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art290Para3FixedTermBounds :
    LegalModel (StateOrganWorkOrderDisturbanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "3"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第290条第3款三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第290条第3款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第290条第3款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art290_para3_fixed_term_bounds_iff (f : StateOrganWorkOrderDisturbanceFixedTermFacts) :
    art290Para3FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art290Para3FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art290_para3_fixed_term_bounds_negated_iff
    (f : StateOrganWorkOrderDisturbanceFixedTermFacts) :
    art290Para3FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art290Para3FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art290_para3_fixed_term_bounds_edges :
    art290Para3FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art290Para3FixedTermBounds.expected ⟨6⟩ = .established ∧
    art290Para3FixedTermBounds.expected ⟨36⟩ = .established ∧
    art290Para3FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 七、第290条第4款：多次组织、资助他人非法聚集罪的构成要件 -/

@[legal_model] structure IllegalGatheringOrganizationFacts where
  /-- 多次组织、资助他人非法聚集。 -/
  repeatedlyOrganizesOrFundsIllegalGathering : FactStatus
  /-- 扰乱社会秩序。 -/
  disturbsSocialOrder : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art290Para4Elements :
    LegalModel (IllegalGatheringOrganizationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "4"
       "多次组织、资助他人非法聚集，扰乱社会秩序，情节严重的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "多次组织、资助他人非法聚集 ∧ 扰乱社会秩序 ∧ 情节严重的，第290条第4款非法聚集组织、资助罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第290条第4款的构成要件：“多次”“组织、资助”“非法聚集”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否多次组织、资助他人非法聚集，是否扰乱社会秩序，是否情节严重。"] },
   fun f =>
     (f.repeatedlyOrganizesOrFundsIllegalGathering.and f.disturbsSocialOrder).and
       f.seriousCircumstances⟩

theorem art290_para4_elements_iff (f : IllegalGatheringOrganizationFacts) :
    art290Para4Elements.expected f = .established ↔
      (f.repeatedlyOrganizesOrFundsIllegalGathering = .established ∧
        f.disturbsSocialOrder = .established ∧ f.seriousCircumstances = .established) := by
  unfold art290Para4Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art290_para4_elements_negated_iff (f : IllegalGatheringOrganizationFacts) :
    art290Para4Elements.expected f = .negated ↔
      (f.repeatedlyOrganizesOrFundsIllegalGathering = .negated ∨
        f.disturbsSocialOrder = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art290Para4Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art290_para4_elements_edges :
    art290Para4Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art290Para4Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art290Para4Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art290Para4Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art290Para4Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art290Para4Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 八、第290条第4款有期徒刑幅度：依照前款（第3款）处三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure IllegalGatheringOrganizationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art290Para4FixedTermBounds :
    LegalModel (IllegalGatheringOrganizationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "4"
       "多次组织、资助他人非法聚集，扰乱社会秩序，情节严重的，依照前款的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 290 "3"
         "处三年以下有期徒刑、拘役或者管制",
         .relatedProvision,
         "第290条第4款明定依照前款（第3款）的规定处罚，第3款处三年以下有期徒刑、拘役或者管制。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第290条第4款依照前款（第3款）规定处罚，“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第290条第4款依前款处罚的有期徒刑闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art290_para4_fixed_term_bounds_iff (f : IllegalGatheringOrganizationFixedTermFacts) :
    art290Para4FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art290Para4FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art290_para4_fixed_term_bounds_negated_iff
    (f : IllegalGatheringOrganizationFixedTermFacts) :
    art290Para4FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art290Para4FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art290_para4_fixed_term_bounds_edges :
    art290Para4FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art290Para4FixedTermBounds.expected ⟨6⟩ = .established ∧
    art290Para4FixedTermBounds.expected ⟨36⟩ = .established ∧
    art290Para4FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art290Para1Elements.reading.source.provision.article.base,
        art290Para1Elements.reading.source.provision.paragraph),
      (art290Para1PrincipalFixedTermBounds.reading.source.provision.article.base,
        art290Para1PrincipalFixedTermBounds.reading.source.provision.paragraph),
      (art290Para1ActiveParticipantFixedTermBounds.reading.source.provision.article.base,
        art290Para1ActiveParticipantFixedTermBounds.reading.source.provision.paragraph),
      (art290Para2Elements.reading.source.provision.article.base,
        art290Para2Elements.reading.source.provision.paragraph),
      (art290Para2PrincipalFixedTermBounds.reading.source.provision.article.base,
        art290Para2PrincipalFixedTermBounds.reading.source.provision.paragraph),
      (art290Para2ActiveParticipantFixedTermBounds.reading.source.provision.article.base,
        art290Para2ActiveParticipantFixedTermBounds.reading.source.provision.paragraph),
      (art290Para3Elements.reading.source.provision.article.base,
        art290Para3Elements.reading.source.provision.paragraph),
      (art290Para3FixedTermBounds.reading.source.provision.article.base,
        art290Para3FixedTermBounds.reading.source.provision.paragraph),
      (art290Para4Elements.reading.source.provision.article.base,
        art290Para4Elements.reading.source.provision.paragraph),
      (art290Para4FixedTermBounds.reading.source.provision.article.base,
        art290Para4FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(290, "1"), (290, "1"), (290, "1"), (290, "2"), (290, "2"), (290, "2"),
        (290, "3"), (290, "3"), (290, "4"), (290, "4")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art290Para1PrincipalFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art290Para1ActiveParticipantFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art290Para2PrincipalFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art290Para2ActiveParticipantFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art290Para3FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art290Para4FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [290, 45, 99] := rfl

end CnLaw.Semantics.CriminalGatheringToDisturbOrder
