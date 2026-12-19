import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》草原生态系统保护核心规则

现行有效，2026-08-15 施行（全国目录 `cn_07_001`；全国骨架
`CnLawNational/S/Ecology/S001`、`CnLawNational/N/Ecology/S001`）。
逐条原文取仓库固定锚点 `lexifina/china-law@8cfb75cfc5` 的
`法律/生态环境法典` 第 0719、0720 条。

本模块只建模第 719、720 条中可判定的禁止、草畜平衡与义务触发规则，按四大组组织：
1. 第 719 条第 1 款：开发利用草原破坏野生动植物生存环境、损害生态系统功能的两项禁止；
2. 第 719 条第 2 款：以草定畜、草畜平衡、超载过牧及其外部核定边界；
3. 第 719 条第 3 款：禁牧休牧的适用情形与补助、奖励资格条件的两种并列读法；
4. 第 720 条：禁止开垦草原、已垦草原退耕还草与限期治理、特定草原采挖植物及破坏植被的禁止与但书。

第 712、714、721 条以原则、规划裁量（“可以”）或引导为主，第 713、715、716、717、718 条
以管理体制、调查监测、基本草原、野生动物保护及防灭火职责为主；本批次不为空泛原则强造定理，
其可判定边界留待后续专题批次。

所有事实状态统一采用 `Organization.FactStatus`，未查明保持未定；载畜量问题只比较同一外部
核定口径的数量，不自行计算标准或推定行政、民事责任；第 720 条第 2 款的但书按法律、行政法规
限定规范类型，不以其他规范形式替代。解释分歧以并列读法保留，不单独选定。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.GrasslandProtection
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑辅助引理 -/

@[legal_auxiliary "三值析取成立当且仅当至少一项成立，供禁止要件组合的证明复用"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立当且仅当原值为否定，供但书与禁止要件组合复用"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 一、第 719 条第 1 款：开发利用草原的两项禁止 -/

@[legal_model] def developmentProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 719, "1"⟩,
        "开发利用草原不得破坏草原野生动植物生存环境，不得损害草原生态系统的功能。"⟩
     methods := [.literal]
     conclusion := "开发利用草原时，破坏野生动植物生存环境与损害生态系统功能是两项并列禁止，任一成立即触及禁止。"
     scopeNote := "仅核第 719 条第 1 款；不判断开发利用活动是否取得许可、是否属于第 712 条所称合理利用，也不规定处罚。"
     externalFacts := ["是否开发利用草原；是否破坏草原野生动植物生存环境；是否损害草原生态系统功能。"] },
   fun developed habitat ecosystem => developed.and (habitat.or ecosystem)⟩

theorem development_prohibition_iff (developed habitat ecosystem : FactStatus) :
    developmentProhibition.expected developed habitat ecosystem = .established ↔
      developed = .established ∧
        (habitat = .established ∨ ecosystem = .established) := by
  simp only [developmentProhibition, FactStatus.and_eq_established_iff,
    or_eq_established_iff]

/-- 任一项损害成立即足以触及禁止，另一项未定不影响；未开发利用则不触发该禁止。 -/
theorem development_one_harm_sufficient (habitat ecosystem : FactStatus) :
    developmentProhibition.expected .established .established ecosystem = .established ∧
    developmentProhibition.expected .established habitat .established = .established ∧
    developmentProhibition.expected .negated .established .established = .negated ∧
    developmentProhibition.expected .negated .negated .negated = .negated := by
  cases habitat <;> cases ecosystem <;> decide

/-! ## 二、第 719 条第 2 款：草畜平衡、超载与过牧 -/

/-- 同一草原的载畜量评估结果。`balanced` 为草畜平衡成立，`overloaded` 为严格超载成立，
`overgrazed` 保留外部过牧认定，`preventionCondition` 为第 2 款所防止的超载或过牧情形。 -/
@[legal_model] structure GrazingAssessment where
  balanced : FactStatus
  overloaded : FactStatus
  overgrazed : FactStatus
  preventionCondition : FactStatus
  deriving DecidableEq

@[legal_model] def grazingAssessment :
    LegalModel (Option Nat → Option Nat → FactStatus → GrazingAssessment) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 719, "2"⟩,
        "国家实行以草定畜、草畜平衡制度，防止超载过牧。县级以上地方人民政府林业草原主管部门按照国务院林业草原主管部门制定的草原载畜量标准，结合当地实际情况，考虑野生动物生存繁衍合理需求，定期核定草原载畜量。"⟩
     methods := [.literal, .systematic]
     conclusion := "同一核定口径下，实际载畜量不超过核定载畜量即为草畜平衡，严格超过即为超载；超载与外部认定的过牧均构成第 2 款所防止的‘超载过牧’情形。"
     scopeNote := "仅判断草畜平衡、超载及所防止情形；不判断行政处罚或牧民私人义务，不自行计算、调整或核定载畜量，也不判断‘考虑野生动物生存繁衍合理需求’的实质合理性。"
     assumptions := ["核定载畜量与实际载畜量采用同一外部核定口径的自然数，模型不作不同牲畜单位折算；缺失值以 none 表示，不视同为零。"]
     externalFacts := ["国务院林业草原主管部门制定的载畜量标准；县级以上地方人民政府林业草原主管部门依法定期核定的适用载畜量；实际载畜量；是否构成过牧。"] },
   fun capacity actual overgrazing =>
     let status : FactStatus × FactStatus :=
       match capacity, actual with
       | some c, some a =>
           if a ≤ c then (.established, .negated) else (.negated, .established)
       | _, _ => (.undetermined, .undetermined)
     { balanced := status.1
       overloaded := status.2
       overgrazed := overgrazing
       preventionCondition := status.2.or overgrazing }⟩

/-- 两项载畜量均已核定时的精确边界：相等属于草畜平衡，严格超过才是超载。 -/
theorem grazing_balance_iff (c a : Nat) (g : FactStatus) :
    let r := grazingAssessment.expected (some c) (some a) g
    (r.balanced = .established ↔ a ≤ c) ∧
    (r.overloaded = .established ↔ c < a) := by
  simp only [grazingAssessment]
  by_cases h : a ≤ c
  · have hn : ¬ c < a := by omega
    simp [h, hn]
  · have hgt : c < a := by omega
    simp [h, hgt]

/-- 过牧是与超载分别核定的外部事实；载畜量或实际数量未查明时，平衡与超载均保持未定，
且外部过牧成立仍足以触发所防止情形，外部过牧否定时则不能由缺失数量推出否定。 -/
theorem grazing_prevention_iff (capacity actual : Option Nat) (g : FactStatus) :
    (grazingAssessment.expected capacity actual g).overgrazed = g ∧
    ((grazingAssessment.expected capacity actual g).preventionCondition = .established ↔
      (grazingAssessment.expected capacity actual g).overloaded = .established ∨
        g = .established) ∧
    (capacity = none ∨ actual = none →
      (grazingAssessment.expected capacity actual g).balanced = .undetermined ∧
      (grazingAssessment.expected capacity actual g).overloaded = .undetermined ∧
      ((grazingAssessment.expected capacity actual g).preventionCondition = .established ↔
        g = .established)) := by
  constructor
  · rfl
  · constructor
    · exact or_eq_established_iff _ _
    · intro h
      cases capacity with
      | none =>
          cases g <;> simp [grazingAssessment, FactStatus.or]
      | some c =>
          cases actual with
          | none =>
              cases g <;> simp [grazingAssessment, FactStatus.or]
          | some a => exact absurd h (by simp)

/-! ## 三、第 719 条第 3 款：禁牧休牧情形与补助、奖励资格 -/

/-- 第 3 款前句明列的草原情形；任一成立即纳入禁牧、休牧适用判断范围。 -/
@[legal_model, legal_non_action] inductive RestGround where
  | severeDegradation
  | desertified
  | salinized
  | rockyDesertified
  | fragileArea
  deriving DecidableEq

@[legal_model] def restGrounds : LegalModel (List RestGround) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 719, "3"⟩,
        "国家对严重退化、沙化、盐碱化、石漠化的草原和生态脆弱区的草原，实行禁牧、休牧，对落实禁牧、休牧和草畜平衡的农牧民给予补助或者奖励。"⟩
     methods := [.literal]
     conclusion := "严重退化、沙化、盐碱化、石漠化四类草原与生态脆弱区草原并列列明，任一情形落入第 3 款适用范围。"
     scopeNote := "仅识别前句情形类别；不决定具体草原适用禁牧还是休牧，也不判断补助奖励的数额。" },
   [.severeDegradation, .desertified, .salinized, .rockyDesertified, .fragileArea]⟩

@[legal_model] def restGroundTerms : LegalModel.EnumerationMapping restGrounds where
  entries := [("严重退化", [.severeDegradation]), ("沙化", [.desertified]),
              ("盐碱化", [.salinized]), ("石漠化", [.rockyDesertified]),
              ("生态脆弱区", [.fragileArea])]

@[legal_model] def restMeasureTrigger :
    LegalModel ((RestGround → FactStatus) → FactStatus) :=
  ⟨{ source := restGrounds.reading.source
     methods := [.literal]
     conclusion := "五类情形任一成立即触发第 3 款禁牧、休牧的适用范围判断。"
     scopeNote := "只判断是否落入适用情形，不把‘实行禁牧、休牧’改写成农牧民的私人禁止义务，也不判断具体措施选择。"
     externalFacts := ["各项草原退化、沙化、盐碱化、石漠化及生态脆弱区事实分别核定。"] },
   fun ground =>
     (ground .severeDegradation).or
       ((ground .desertified).or
         ((ground .salinized).or
           ((ground .rockyDesertified).or (ground .fragileArea))))⟩

/-- 第 3 款补助、奖励条件所列三项措施。 -/
@[legal_model, legal_non_action] inductive Measure where
  | ban
  | rest
  | balance
  deriving DecidableEq

@[legal_model] def subsidyMeasures : LegalModel (List Measure) :=
  ⟨{ source := restGrounds.reading.source
     methods := [.literal]
     conclusion := "后句明列禁牧、休牧和草畜平衡三项措施。"
     scopeNote := "仅识别三项措施名称；是否要求同时落实由并列读法处理。" },
   [.ban, .rest, .balance]⟩

@[legal_model] def subsidyMeasuresTerms : LegalModel.EnumerationMapping subsidyMeasures where
  entries := [("禁牧", [.ban]), ("休牧", [.rest]), ("草畜平衡", [.balance])]

/-- 措施对特定农牧民是否适用，以及是否已落实，分别外部核定。 -/
@[legal_model] structure SubsidyFacts where
  required : Measure → FactStatus
  implemented : Measure → FactStatus

/-- 并列输出两项资格条件：第一项要求三项措施全部落实；第二项按实际适用措施逐项要求落实，
且至少一项措施适用。两者并列保留，不单独选定。 -/
@[legal_model] def subsidyEligibility :
    LegalModel (SubsidyFacts → FactStatus × FactStatus) :=
  ⟨{ source := restGrounds.reading.source
     methods := [.literal, .systematic]
     conclusion := "第一种读法按‘禁牧、休牧和草畜平衡’三项累积均须落实；第二种读法按农牧民实际适用的措施分配要求，未适用措施不要求落实。"
     scopeNote := "仅并列判断两种读法下的补助、奖励资格条件；不判断行政机关是否实际给予、选择补助还是奖励、数额与预算，也不将其中一种读法当作已获确认的结论。"
     externalFacts := ["各项措施对该农牧民是否适用及是否已落实分别核定。"] },
   fun f =>
     let banDone := f.implemented .ban
     let restDone := f.implemented .rest
     let balanceDone := f.implemented .balance
     let allThree := (banDone.and restDone).and balanceDone
     let anyRequired := (f.required .ban).or ((f.required .rest).or (f.required .balance))
     let satisfied (m : Measure) : FactStatus := (f.required m).not.or (f.implemented m)
     let distributed :=
       anyRequired.and ((satisfied .ban).and ((satisfied .rest).and (satisfied .balance)))
     (allThree, distributed)⟩

/-- 合成事实：仅禁牧和草畜平衡适用且已落实，休牧不适用，用于展示两种资格读法的分歧。 -/
@[legal_auxiliary "检验第719条第3款两种补助资格读法分歧的合成事实输入，不主张个案事实"]
private def divergentApplicant : SubsidyFacts :=
  { required := fun m => match m with
      | .ban => .established
      | .rest => .negated
      | .balance => .established
    implemented := fun m => match m with
      | .ban => .established
      | .rest => .negated
      | .balance => .established }

/-- 两种合法读法并列保留：累计三项读法否定资格，按适用措施分配读法确认资格。 -/
@[legal_model] def subsidyReadings :
    LegalModel
      (Interpretation.Candidate SubsidyFacts × Interpretation.Candidate SubsidyFacts) :=
  ⟨{ source := restGrounds.reading.source
     methods := [.literal, .systematic]
     conclusion := "第 719 条第 3 款‘落实禁牧、休牧和草畜平衡’存在三项累计与按实际适用措施分配两种开放读法。"
     scopeNote := "两候选均记录为可接受的开放读法，尚待有权解释确认；不据此单独选定其一。" },
   ({ id := "cumulative-three"
      provisionId := "cn_07_001:2026-08-15:719.3"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "中华人民共和国生态环境法典第719条第3款"
                 scopeNote := "按禁牧、休牧和草畜平衡三项并列均须落实理解。" }
      status := .admissibleOpen
      applies := fun _ => True
      holds := fun f => (subsidyEligibility.expected f).1 = .established },
    { id := "distributive-applicable"
      provisionId := "cn_07_001:2026-08-15:719.3"
      methods := [.systematic]
      basis := { kind := .statutoryText, sourceTitle := "中华人民共和国生态环境法典第719条第3款"
                 scopeNote := "按农牧民实际适用措施逐项落实理解，未适用措施不要求落实。" }
      status := .admissibleOpen
      applies := fun _ => True
      holds := fun f => (subsidyEligibility.expected f).2 = .established })⟩

/-- 五类草原情形任一成立即触发禁牧休牧适用范围；在仅适用禁牧与草畜平衡的合成场景下，
累计三项读法否定资格而按适用措施分配读法确认资格，两种开放读法分歧并列保留。 -/
theorem rest_trigger_and_subsidy_readings (ground : RestGround → FactStatus) :
    (restMeasureTrigger.expected ground = .established ↔
      ground .severeDegradation = .established ∨
        ground .desertified = .established ∨
        ground .salinized = .established ∨
        ground .rockyDesertified = .established ∨
        ground .fragileArea = .established) ∧
    ((subsidyEligibility.expected divergentApplicant).1 = .negated ∧
      (subsidyEligibility.expected divergentApplicant).2 = .established ∧
      ¬ subsidyReadings.expected.1.holds divergentApplicant ∧
      subsidyReadings.expected.2.holds divergentApplicant) := by
  constructor
  · simp only [restMeasureTrigger, or_eq_established_iff]
  · simp [subsidyEligibility, subsidyReadings, divergentApplicant,
      FactStatus.and, FactStatus.or, FactStatus.not]

/-! ## 四、第 720 条第 1 款：禁止开垦与已垦草原退耕还草、限期治理 -/

@[legal_model] structure ReclamationFacts where
  reclaiming : FactStatus
  alreadyReclaimed : FactStatus
  severeErosion : FactStatus
  desertificationTrend : FactStatus
  needsImprovement : FactStatus
  causedDesertification : FactStatus
  causedSalinization : FactStatus
  causedRockyDesertification : FactStatus
  deriving DecidableEq

@[legal_model] structure ReclaimedDuties where
  reclaimProhibited : FactStatus
  returnToGrasslandDuty : FactStatus
  remediationDuty : FactStatus
  deriving DecidableEq

@[legal_model] def reclaimedGrassland :
    LegalModel (ReclamationFacts → ReclaimedDuties) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 720, "1"⟩,
        "禁止开垦草原。对水土流失严重、有沙化趋势、需要改善生态环境的已垦草原，应当有计划、有步骤地退耕还草；已造成沙化、盐碱化、石漠化的，应当限期治理。"⟩
     methods := [.literal, .systematic]
     conclusion := "开垦草原本身受禁止；已垦草原具备水土流失严重、有沙化趋势、需要改善生态环境任一情形即触发退耕还草义务，已造成沙化、盐碱化、石漠化任一情形即触发限期治理义务。"
     scopeNote := "仅判断禁止是否触及及两项义务是否触发；不判断义务是否已履行、计划与步骤是否合理、治理期限是否届满，第 1 款未设除外规定。按句意将两项义务限于已垦草原；如就‘已造成’的对象作更宽解释须另行法源核对。"
     externalFacts := ["开垦行为、是否已垦草原，以及水土流失、沙化趋势、生态改善需要、已造成沙化、盐碱化、石漠化各项事实分别核定。"] },
   fun f =>
     { reclaimProhibited := f.reclaiming
       returnToGrasslandDuty :=
         f.alreadyReclaimed.and
           (f.severeErosion.or (f.desertificationTrend.or f.needsImprovement))
       remediationDuty :=
         f.alreadyReclaimed.and
           (f.causedDesertification.or
             (f.causedSalinization.or f.causedRockyDesertification)) }⟩

/-- 开垦禁止与两项义务分别触发，互不吸收；两项义务均以已垦草原为前提。 -/
theorem reclaimed_grassland_duties_iff (f : ReclamationFacts) :
    let r := reclaimedGrassland.expected f
    (r.reclaimProhibited = .established ↔ f.reclaiming = .established) ∧
    (r.returnToGrasslandDuty = .established ↔
      f.alreadyReclaimed = .established ∧
        (f.severeErosion = .established ∨
          f.desertificationTrend = .established ∨ f.needsImprovement = .established)) ∧
    (r.remediationDuty = .established ↔
      f.alreadyReclaimed = .established ∧
        (f.causedDesertification = .established ∨
          f.causedSalinization = .established ∨
            f.causedRockyDesertification = .established)) := by
  simp [reclaimedGrassland, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-! ## 五、第 720 条第 2 款：特定草原上的禁止与法律、行政法规但书 -/

/-- 第 2 款明列的限制区域情形，共八类。 -/
@[legal_model, legal_non_action] inductive RestrictedArea where
  | desert
  | semiDesert
  | severeDegradation
  | desertified
  | salinized
  | rockyDesertified
  | soilEroded
  | fragileArea
  deriving DecidableEq

@[legal_model] def restrictedAreas : LegalModel (List RestrictedArea) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 720, "2"⟩,
        "禁止在荒漠、半荒漠和严重退化、沙化、盐碱化、石漠化、水土流失的草原以及生态脆弱区的草原上采挖植物和从事破坏草原植被的其他活动，法律、行政法规另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "荒漠、半荒漠，严重退化、沙化、盐碱化、石漠化、水土流失的草原，以及生态脆弱区的草原，共八类情形并列；任一落入即在限制区域范围内。"
     scopeNote := "仅识别区域情形；不判断具体行为是否属于采挖植物或其他破坏植被活动，也不处理但书。" },
   [.desert, .semiDesert, .severeDegradation, .desertified, .salinized,
    .rockyDesertified, .soilEroded, .fragileArea]⟩

@[legal_model] def restrictedAreaTerms : LegalModel.EnumerationMapping restrictedAreas where
  entries := [("荒漠", [.desert]), ("半荒漠", [.semiDesert]),
              ("严重退化", [.severeDegradation]), ("沙化", [.desertified]),
              ("盐碱化", [.salinized]), ("石漠化", [.rockyDesertified]),
              ("水土流失", [.soilEroded]), ("生态脆弱区", [.fragileArea])]

/-- 第 2 款禁止的两类活动：采挖植物，以及从事破坏草原植被的其他活动。 -/
@[legal_model, legal_non_action] inductive RestrictedActivity where
  | plantDigging
  | otherVegetationDamage
  deriving DecidableEq

@[legal_model] def restrictedActivities : LegalModel (List RestrictedActivity) :=
  ⟨{ source := restrictedAreas.reading.source
     methods := [.literal]
     conclusion := "采挖植物与从事破坏草原植被的其他活动并列受禁，任一成立即属禁止活动范围。"
     scopeNote := "‘其他活动’为开放活动类型，其具体行为由外部事实核定；此处不限定具体活动方式。" },
   [.plantDigging, .otherVegetationDamage]⟩

@[legal_model] def restrictedActivityTerms :
    LegalModel.EnumerationMapping restrictedActivities where
  entries := [("采挖植物", [.plantDigging]),
              ("破坏草原植被的其他活动", [.otherVegetationDamage])]

/-- 第 720 条第 2 款但书所指的规范形式。法律、行政法规为明列可成立但书的规范类型；
其余形式不属该但书范围，标记为辅助范围外状态。 -/
@[legal_model, legal_non_action] inductive ExceptionSource where
  | law
  | administrativeRegulation
  | localRegulation
  | rule
  | other
  deriving DecidableEq

attribute [legal_auxiliary "地方性法规不属于第720条第2款但书明列的法律、行政法规范围"]
  ExceptionSource.localRegulation
attribute [legal_auxiliary "部门规章不属于第720条第2款但书明列的法律、行政法规范围"]
  ExceptionSource.rule
attribute [legal_auxiliary "其他规范形式不属于第720条第2款但书明列的法律、行政法规范围"]
  ExceptionSource.other

@[legal_model] def exceptionSources : LegalModel (List ExceptionSource) :=
  ⟨{ source := restrictedAreas.reading.source
     methods := [.literal]
     conclusion := "但书明列法律、行政法规两类规范形式；地方性法规、规章等其他形式不在其列。"
     scopeNote := "仅识别规范形式；是否确有与该行为、地域及情形对应的除外规定另行核定。" },
   [.law, .administrativeRegulation]⟩

@[legal_model] def exceptionSourceTerms :
    LegalModel.EnumerationMapping exceptionSources where
  entries := [("法律", [.law]), ("行政法规", [.administrativeRegulation])]

/-- 但书是否成立：规范形式为法律或行政法规时取‘另有规定’事实；其他形式即使有规定亦不成立；
规范形式未查明时，只有‘另有规定’已被否定才否定但书，否则保持未定。 -/
@[legal_model] def exceptionStatus (provided : FactStatus)
    (source : Option ExceptionSource) : FactStatus :=
  match source with
  | none => provided.and .undetermined
  | some .law => provided
  | some .administrativeRegulation => provided
  | some .localRegulation => .negated
  | some .rule => .negated
  | some .other => .negated

@[legal_model] def restrictedProhibition :
    LegalModel
      ((RestrictedArea → FactStatus) → FactStatus → FactStatus → FactStatus →
        Option ExceptionSource → FactStatus) :=
  ⟨{ source := restrictedAreas.reading.source
     methods := [.literal, .systematic]
     conclusion := "限制区域、禁止活动与但书不成立三项同时具备才触及禁止；法律、行政法规另有规定成立时，禁止不适用。"
     scopeNote := "仅核第 720 条第 2 款；不判断具体法律、行政法规除外规定的适用范围，不把地方性法规、规章当作但书，也不判断行政责任。"
     externalFacts := ["各项区域情形、采挖植物或破坏草原植被活动、法律或行政法规对该行为在该情形下另有规定及其规范形式分别核定。"] },
   fun area plantDigging otherDamage provided source =>
     let inArea :=
       (area .desert).or
         ((area .semiDesert).or
           ((area .severeDegradation).or
             ((area .desertified).or
               ((area .salinized).or
                 ((area .rockyDesertified).or
                   ((area .soilEroded).or (area .fragileArea)))))))
     let activity := plantDigging.or otherDamage
     inArea.and (activity.and (exceptionStatus provided source).not)⟩

/-- 禁止触发的充要条件：落入任一限制区域、从事任一禁止活动，且但书不成立。 -/
theorem restricted_prohibition_iff (area : RestrictedArea → FactStatus)
    (plantDigging otherDamage provided : FactStatus)
    (source : Option ExceptionSource) :
    restrictedProhibition.expected area plantDigging otherDamage provided source =
        .established ↔
      ((area .desert = .established ∨
          (area .semiDesert = .established ∨
            (area .severeDegradation = .established ∨
              (area .desertified = .established ∨
                (area .salinized = .established ∨
                  (area .rockyDesertified = .established ∨
                    (area .soilEroded = .established ∨
                      area .fragileArea = .established))))))) ∧
        (plantDigging = .established ∨ otherDamage = .established) ∧
        exceptionStatus provided source = .negated) := by
  simp only [restrictedProhibition, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff]

/-- 但书的规范形式边界及对禁止的效果：法律、行政法规另有规定成立时排除禁止；
地方性法规、规章等其他形式即使有规定也不排除禁止；规范形式未查明时不得推出但书成立。 -/
theorem exception_source_boundary (provided : FactStatus) :
    exceptionStatus provided (some .law) = provided ∧
    exceptionStatus provided (some .administrativeRegulation) = provided ∧
    exceptionStatus provided (some .localRegulation) = .negated ∧
    exceptionStatus provided (some .rule) = .negated ∧
    exceptionStatus provided (some .other) = .negated ∧
    exceptionStatus provided none ≠ .established ∧
    restrictedProhibition.expected (fun _ => .established) .established .negated
        provided (some .law) = provided.not ∧
    restrictedProhibition.expected (fun _ => .established) .established .negated
        provided (some .localRegulation) = .established := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · cases provided <;> decide
  · cases provided <;> rfl
  · cases provided <;> rfl

-- 对照分片登记，防止条号或款号错移。顺序为开发禁止、草畜平衡、禁牧休牧、退耕还草、限制区域。
example :
    [developmentProhibition.reading.source, grazingAssessment.reading.source,
     restGrounds.reading.source, reclaimedGrassland.reading.source,
     restrictedAreas.reading.source].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(719, "1"), (719, "2"), (719, "3"), (720, "1"), (720, "2")] := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.GrasslandProtection
