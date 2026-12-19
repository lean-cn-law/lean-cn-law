import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》化学物质污染风险管控核心规则

《中华人民共和国生态环境法典》（`cn_07_001`，2026-08-15 施行）第五章“化学物质污染风险
管控”第 644–652 条。本模块选取第 644、647、649、650、651 条建立可判定模型：

- 第 644 条：化学物质七类活动的遵守国家规定与防止污染义务；以及“具体办法由国务院
  制定”的授权留白（未制定具体办法时不额外推定私人禁止）；
- 第 647 条：化学物质污染信息调查中的信息提供义务；
- 第 649 条：重点管控新污染物清单中化学物质生产、进口及使用其生产产品的清单措施
  遵守义务；
- 第 650 条：新化学物质生产、进口前的事前登记申请义务；
- 第 651 条：无登记证或不按登记证要求生产、进口新化学物质的两类禁止。

第 645、646、648 条主要为体系建设、监督管理与部门推动替代的机构性/政策性规定，第 652
条为转致条款，未在本模块另设私人行为规则；其体系衔接在映射页说明。全部事实以
`FactStatus` 三值表示，未核定事实不推定为成立，也不推定为违法。重点管控新污染物清单
内容、危险特性、登记证要求、调查开展与行为事实均为外部核定事实，模型不自行创设清单
内容、名录、数值阈值或行政许可程序。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.ChemicalSubstances
open CnLaw CnLaw.Organization

/-! ## 三值逻辑证明辅助（非法律判断） -/

@[legal_auxiliary "三值逻辑否定成立条件的通用分解，仅用于证明"]
private theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_auxiliary "三值逻辑否定成立条件的通用分解，仅用于证明"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取达到否定条件的通用分解，仅用于证明"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑辅助：右项成立时与否定后件合取，不构成法律判断"]
private theorem fs_and_not_eq_negated_of_right (a b : FactStatus) (hb : b = .established) :
    a.and b.not = .negated := by rw [hb]; cases a <;> decide

@[legal_auxiliary "三值逻辑辅助：右项否定时合取为否定，不构成法律判断"]
private theorem fs_and_eq_negated_of_right (a b : FactStatus) (hb : b = .negated) :
    a.and b = .negated := by rw [hb]; cases a <;> decide

/-! ## 第 644 条：化学物质活动义务与国务院具体办法授权 -/

@[legal_source] def art644 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 644, "1"⟩
  quotation := "国家加强化学物质污染风险管控。生产、进口、储存、运输、销售、使用、处置化学物质，应当遵守国家规定，防止污染环境，保障公众健康。具体办法由国务院制定。"

/-- 第 644 条第 2 句所列七类化学物质活动的履行情况。`coveredActivity` 表示行为落入
生产、进口、储存、运输、销售、使用、处置七类之一；`compliesWithStateRules` 表示是否
遵守现行国家规定；`preventsPollution` 表示是否防止污染环境。“保障公众健康”作为规范
目的，不单列为独立的事实要件。 -/
@[legal_model] structure RiskControl where
  coveredActivity : FactStatus
  compliesWithStateRules : FactStatus
  preventsPollution : FactStatus

@[legal_model] structure RiskControlOutcome where
  inScope : FactStatus
  breach : FactStatus

@[legal_model] def riskControlBreach (r : RiskControl) : FactStatus :=
  r.coveredActivity.and
    ((r.compliesWithStateRules.and r.preventsPollution).not)

@[legal_model] def riskControl :
    LegalModel (RiskControl → RiskControlOutcome) :=
  ⟨{ source := art644
     methods := [.literal]
     conclusion := "生产、进口、储存、运输、销售、使用、处置化学物质的行为人应当遵守国家规定，防止污染环境，保障公众健康；行为落入七类活动之一而未遵守国家规定或者未防止污染环境，构成该义务的违反状态。"
     scopeNote := "仅判断第2句对化学物质七类活动的遵守国家规定与防止污染环境义务；保障公众健康作为规范目的不单列独立要件。本模型不判断具体行政处罚、许可或其他条款责任。"
     assumptions := ["行为是否落入七类活动之一、是否遵守国家规定及是否防止污染环境分别由外部事实核定；同一行为符合多项活动时按同一义务判断。"]
     externalFacts := ["行为属于生产、进口、储存、运输、销售、使用、处置化学物质之一；现行国家规定的具体内容；行为是否遵守国家规定；是否防止污染环境。"] },
   fun r => ⟨r.coveredActivity, riskControlBreach r⟩⟩

theorem risk_control_scope_iff (r : RiskControl) :
    (riskControl.expected r).inScope = .established ↔
      r.coveredActivity = .established := Iff.rfl

theorem risk_control_breach_iff (r : RiskControl) :
    (riskControl.expected r).breach = .established ↔
      r.coveredActivity = .established ∧
        (r.compliesWithStateRules = .negated ∨
          r.preventsPollution = .negated) := by
  change riskControlBreach r = .established ↔ _
  unfold riskControlBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      fs_and_eq_negated_iff]

/-- 行为是否属于七类活动未核定时，不得推定第644条义务或违反成立。 -/
theorem risk_control_unknown_activity (r : RiskControl)
    (h : r.coveredActivity = .undetermined) :
    (riskControl.expected r).inScope = .undetermined ∧
    (riskControl.expected r).breach ≠ .established := by
  constructor
  · exact h
  · intro hb
    have hcov : r.coveredActivity = .established :=
      (risk_control_breach_iff r).mp hb |>.1
    rw [h] at hcov
    cases hcov

/-- 行为落入七类活动但合规或防污情况未核定时，不得推定违反成立。 -/
theorem risk_control_unknown_compliance (r : RiskControl)
    (hc : r.coveredActivity = .established)
    (hr : r.compliesWithStateRules = .undetermined)
    (hp : r.preventsPollution = .established) :
    (riskControl.expected r).breach = .undetermined := by
  change riskControlBreach r = .undetermined
  unfold riskControlBreach
  rw [hc, hr, hp]
  decide

/-- 已遵守国家规定且防止污染环境时，第644条第2句的违反状态不成立。 -/
theorem risk_control_compliant (r : RiskControl)
    (hc : r.coveredActivity = .established)
    (hr : r.compliesWithStateRules = .established)
    (hp : r.preventsPollution = .established) :
    (riskControl.expected r).breach = .negated := by
  change riskControlBreach r = .negated
  unfold riskControlBreach
  rw [hc, hr, hp]
  decide

/-- 第 644 条第 3 句授权国务院制定具体办法。具体办法是否已经制定、其内容是否对特定
行为作出禁止性规定，均属外部核定事实；本模型以二者合取表示依该授权产生的禁止状态，
不将授权留白本身当作私人禁止，也不将缺少具体办法定性为法律漏洞。 -/
@[legal_model] structure DelegatedMeasures where
  specificMeasuresFormulated : FactStatus
  measuresProhibitConduct : FactStatus

@[legal_model] def delegatedMeasureBan (d : DelegatedMeasures) : FactStatus :=
  d.specificMeasuresFormulated.and d.measuresProhibitConduct

@[legal_model] def delegatedMeasures :
    LegalModel (DelegatedMeasures → FactStatus) :=
  ⟨{ source := art644
     methods := [.literal, .systematic]
     conclusion := "本句将具体办法的制定授权给国务院；授权本身未直接设定具体私人禁止，只有国务院已依授权制定具体办法且该办法对相关行为作出禁止性规定时，才发生该授权下的禁止状态。"
     scopeNote := "“具体办法由国务院制定”属于授权立法留白（constructiveLeave）：未制定具体办法时，本模型不据此额外推定私人行为受禁止；既有国家规定下的第2句义务仍按其自身要件独立判断。本模型不审查国务院制定具体办法的权限、程序或内容的合法性。"
     assumptions := ["具体办法是否已制定及其是否禁止相关行为分别由外部事实核定；未将尚未制定的办法内容虚构为现行规范。"]
     externalFacts := ["国务院是否已依第644条制定具体办法；该具体办法是否对特定行为作出禁止性规定及其适用范围。"] },
   delegatedMeasureBan⟩

theorem delegated_measure_ban_iff (d : DelegatedMeasures) :
    delegatedMeasures.expected d = .established ↔
      d.specificMeasuresFormulated = .established ∧
        d.measuresProhibitConduct = .established := by
  change delegatedMeasureBan d = .established ↔ _
  unfold delegatedMeasureBan
  exact FactStatus.and_eq_established_iff _ _

/-- 国务院尚未制定具体办法时，不因第644条授权条款本身产生额外禁止。 -/
theorem delegated_measures_absent_no_ban (d : DelegatedMeasures)
    (h : d.specificMeasuresFormulated = .negated) :
    delegatedMeasures.expected d = .negated := by
  change delegatedMeasureBan d = .negated
  unfold delegatedMeasureBan
  rw [h]
  cases d.measuresProhibitConduct <;> rfl

/-- 第644条第2句义务的成立与违反仅取决于行为是否落入七类活动及是否遵守国家规定、
防止污染环境，不因国务院尚未制定具体办法而停止或扩张。 -/
theorem risk_control_duty_independent_of_delegation
    (r : RiskControl) (d : DelegatedMeasures)
    (hnot : d.specificMeasuresFormulated = .negated) :
    ((riskControl.expected r).breach = .established ↔
        r.coveredActivity = .established ∧
          (r.compliesWithStateRules = .negated ∨
            r.preventsPollution = .negated)) ∧
      delegatedMeasures.expected d = .negated := by
  constructor
  · exact risk_control_breach_iff r
  · exact delegated_measures_absent_no_ban d hnot

/-! ## 第 647 条：化学物质污染信息调查中的信息提供义务 -/

@[legal_source] def art647 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 647, "1"⟩
  quotation := "国务院生态环境主管部门根据化学物质的危害特性等定期组织开展化学物质污染信息调查，生产、进口、销售化学物质和使用化学物质生产产品的企业事业单位应当按照规定提供调查所需的化学物质的物理化学性质、数量、用途、危害特性、排放等信息。"

/-- 第 647 条信息提供义务的事实结构。`investigationCarriedOut` 表示国务院生态环境主管
部门已依法组织开展化学物质污染信息调查并向该类主体要求提供调查所需信息；
`providedRequiredInformation` 表示是否已提供调查所需的全部信息。“等”保持开放列举，
不将原文明列的物理化学性质、数量、用途、危害特性、排放作为封闭清单。 -/
@[legal_model] structure InformationSurvey where
  isEnterpriseOrInstitution : FactStatus
  producesImportsOrSellsChemical : FactStatus
  usesChemicalToProduceProduct : FactStatus
  investigationCarriedOut : FactStatus
  providedRequiredInformation : FactStatus

@[legal_model] structure InformationSurveyOutcome where
  inScope : FactStatus
  dutyTriggered : FactStatus
  breach : FactStatus

@[legal_model] def informationSurveyInScope (s : InformationSurvey) : FactStatus :=
  s.isEnterpriseOrInstitution.and
    (s.producesImportsOrSellsChemical.or s.usesChemicalToProduceProduct)

@[legal_model] def informationSurveyDuty (s : InformationSurvey) : FactStatus :=
  (informationSurveyInScope s).and s.investigationCarriedOut

@[legal_model] def informationSurveyBreach (s : InformationSurvey) : FactStatus :=
  (informationSurveyDuty s).and s.providedRequiredInformation.not

@[legal_model] def informationSurveyModel :
    LegalModel (InformationSurvey → InformationSurveyOutcome) :=
  ⟨{ source := art647
     methods := [.literal, .systematic]
     conclusion := "生产、进口、销售化学物质的企业事业单位，以及使用化学物质生产产品的企业事业单位，在国务院生态环境主管部门组织开展化学物质污染信息调查时，应当按照规定提供调查所需的物理化学性质、数量、用途、危害特性、排放等信息；负有提供义务而未提供所需信息的，构成该义务的违反状态。"
     scopeNote := "仅核对第647条信息提供义务的主体范围、调查触发与提供违反状态；调查是否已针对该类主体开展并要求提供信息、按照规定提供的方式与期限，以及所需信息的完整范围均由外部事实与规范核定。文本“等”为开放列举，不把列明信息当作封闭清单。"
     assumptions := ["企业事业单位身份、生产/进口/销售化学物质或使用化学物质生产产品的活动、调查开展及信息提供情况分别核定；调查未开展时不预先推定提供义务已经触发。"]
     externalFacts := ["主体是否为企业事业单位；是否生产、进口、销售化学物质或使用化学物质生产产品；国务院生态环境主管部门是否已依法组织开展调查并要求提供调查所需信息；是否已按规定提供调查所需的全部信息。"] },
   fun s => ⟨informationSurveyInScope s, informationSurveyDuty s,
     informationSurveyBreach s⟩⟩

theorem information_scope_iff (s : InformationSurvey) :
    (informationSurveyModel.expected s).inScope = .established ↔
      s.isEnterpriseOrInstitution = .established ∧
        (s.producesImportsOrSellsChemical = .established ∨
          s.usesChemicalToProduceProduct = .established) := by
  change informationSurveyInScope s = .established ↔ _
  unfold informationSurveyInScope
  rw [FactStatus.and_eq_established_iff, fs_or_eq_established_iff]

theorem information_duty_iff (s : InformationSurvey) :
    (informationSurveyModel.expected s).dutyTriggered = .established ↔
      s.isEnterpriseOrInstitution = .established ∧
        (s.producesImportsOrSellsChemical = .established ∨
          s.usesChemicalToProduceProduct = .established) ∧
        s.investigationCarriedOut = .established := by
  change informationSurveyDuty s = .established ↔ _
  unfold informationSurveyDuty
  rw [FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨hscope, hinv⟩
    have hscope' : informationSurveyInScope s = .established := hscope
    unfold informationSurveyInScope at hscope'
    rw [FactStatus.and_eq_established_iff, fs_or_eq_established_iff] at hscope'
    exact ⟨hscope'.1, hscope'.2, hinv⟩
  · rintro ⟨hent, hroles, hinv⟩
    refine ⟨?_, hinv⟩
    unfold informationSurveyInScope
    rw [FactStatus.and_eq_established_iff, fs_or_eq_established_iff]
    exact ⟨hent, hroles⟩

theorem information_breach_iff (s : InformationSurvey) :
    (informationSurveyModel.expected s).breach = .established ↔
      s.isEnterpriseOrInstitution = .established ∧
        (s.producesImportsOrSellsChemical = .established ∨
          s.usesChemicalToProduceProduct = .established) ∧
        s.investigationCarriedOut = .established ∧
        s.providedRequiredInformation = .negated := by
  change informationSurveyBreach s = .established ↔ _
  unfold informationSurveyBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]
  constructor
  · rintro ⟨hduty, hnot⟩
    have hduty' : informationSurveyDuty s = .established := hduty
    have hiff := (information_duty_iff s).mp hduty'
    exact ⟨hiff.1, hiff.2.1, hiff.2.2, hnot⟩
  · rintro ⟨hent, hroles, hinv, hnot⟩
    refine ⟨?_, hnot⟩
    exact (information_duty_iff s).mpr ⟨hent, hroles, hinv⟩

/-- 调查未开展时，第647条信息提供义务及其违反状态均不成立。 -/
theorem information_no_investigation (s : InformationSurvey)
    (h : s.investigationCarriedOut = .negated) :
    (informationSurveyModel.expected s).dutyTriggered = .negated ∧
    (informationSurveyModel.expected s).breach = .negated := by
  constructor
  · change informationSurveyDuty s = .negated
    unfold informationSurveyDuty
    exact fs_and_eq_negated_of_right (informationSurveyInScope s)
      s.investigationCarriedOut h
  · change informationSurveyBreach s = .negated
    unfold informationSurveyBreach
    have hd : informationSurveyDuty s = .negated :=
      fs_and_eq_negated_of_right (informationSurveyInScope s)
        s.investigationCarriedOut h
    rw [hd]
    rfl

/-- 主体不属于企业事业单位，或既未生产、进口、销售化学物质也未使用化学物质生产产品时，
本款主体范围不成立，信息提供义务与违反状态均不成立。 -/
theorem information_outside_scope (s : InformationSurvey)
    (h : s.isEnterpriseOrInstitution = .negated ∨
      (s.producesImportsOrSellsChemical = .negated ∧
        s.usesChemicalToProduceProduct = .negated)) :
    (informationSurveyModel.expected s).inScope = .negated ∧
    (informationSurveyModel.expected s).dutyTriggered = .negated ∧
    (informationSurveyModel.expected s).breach = .negated := by
  have hscope : informationSurveyInScope s = .negated := by
    unfold informationSurveyInScope
    rcases h with hb | ⟨h1, h2⟩
    · rw [hb]; rfl
    · have hor : s.producesImportsOrSellsChemical.or
          s.usesChemicalToProduceProduct = .negated := by
        rw [FactStatus.or_eq_negated_iff]
        exact ⟨h1, h2⟩
      rw [hor]
      cases s.isEnterpriseOrInstitution <;> rfl
  have hduty : informationSurveyDuty s = .negated := by
    unfold informationSurveyDuty
    rw [hscope]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · exact hscope
  · exact hduty
  · change informationSurveyBreach s = .negated
    unfold informationSurveyBreach
    rw [hduty]
    rfl

/-- 调查是否开展未核定时，不得推定提供义务或违反成立。 -/
theorem information_unknown_investigation (s : InformationSurvey)
    (hscope : (informationSurveyModel.expected s).inScope = .established)
    (hinv : s.investigationCarriedOut = .undetermined) :
    (informationSurveyModel.expected s).dutyTriggered = .undetermined ∧
    (informationSurveyModel.expected s).breach ≠ .established := by
  have hduty : informationSurveyDuty s = .undetermined := by
    unfold informationSurveyDuty
    have hscope' : informationSurveyInScope s = .established := hscope
    rw [hscope', hinv]
    rfl
  constructor
  · exact hduty
  · intro hb
    have hb' : informationSurveyBreach s = .established := hb
    unfold informationSurveyBreach at hb'
    rw [hduty] at hb'
    exact (FactStatus.and_undetermined_not_established
      s.providedRequiredInformation.not).2 hb'

/-- 已按规定提供调查所需信息时，违反状态不成立。 -/
theorem information_provided_compliant (s : InformationSurvey)
    (hduty : (informationSurveyModel.expected s).dutyTriggered = .established)
    (hprov : s.providedRequiredInformation = .established) :
    (informationSurveyModel.expected s).breach = .negated := by
  change informationSurveyBreach s = .negated
  unfold informationSurveyBreach
  have hduty' : informationSurveyDuty s = .established := hduty
  rw [hduty', hprov]
  decide

/-- 调查已开展且主体负有义务，但是否提供信息未核定时，违反状态保持未定。 -/
theorem information_unknown_provision (s : InformationSurvey)
    (hduty : (informationSurveyModel.expected s).dutyTriggered = .established)
    (hprov : s.providedRequiredInformation = .undetermined) :
    (informationSurveyModel.expected s).breach = .undetermined := by
  change informationSurveyBreach s = .undetermined
  unfold informationSurveyBreach
  have hduty' : informationSurveyDuty s = .established := hduty
  rw [hduty', hprov]
  decide

/-! ## 第 649 条：重点管控新污染物清单及环境风险管控措施遵守义务 -/

@[legal_source] def art649 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 649, "1"⟩
  quotation := "国务院生态环境主管部门会同有关部门，组织开展化学物质污染风险评估，制定公布重点管控新污染物清单并适时调整，明确禁止、限制等环境风险管控措施。生产、进口重点管控新污染物清单中化学物质和使用重点管控新污染物清单中化学物质生产产品的，应当遵守上述环境风险管控措施。"

/-- 第 649 条的事实结构。`chemicalInApplicableList` 表示行为时适用的重点管控新污染物
清单是否列入该化学物质；三项角色事实分别对应生产、进口清单中化学物质与使用清单中
化学物质生产产品；`compliesWithRiskControlMeasures` 表示是否遵守清单明确的禁止、
限制等环境风险管控措施。清单内容与措施均属外部核定，不在模型中虚构。 -/
@[legal_model] structure ListedNewPollutant where
  chemicalInApplicableList : FactStatus
  producesListedSubstance : FactStatus
  importsListedSubstance : FactStatus
  usesListedSubstanceToProduceProduct : FactStatus
  compliesWithRiskControlMeasures : FactStatus

@[legal_model] structure ListedNewPollutantOutcome where
  roleTriggered : FactStatus
  dutyTriggered : FactStatus
  breach : FactStatus

@[legal_model] def listedNewPollutantRole (l : ListedNewPollutant) : FactStatus :=
  (l.producesListedSubstance.or l.importsListedSubstance).or
    l.usesListedSubstanceToProduceProduct

@[legal_model] def listedNewPollutantDuty (l : ListedNewPollutant) : FactStatus :=
  l.chemicalInApplicableList.and (listedNewPollutantRole l)

@[legal_model] def listedNewPollutantBreach (l : ListedNewPollutant) : FactStatus :=
  (listedNewPollutantDuty l).and l.compliesWithRiskControlMeasures.not

@[legal_model] def listedNewPollutantModel :
    LegalModel (ListedNewPollutant → ListedNewPollutantOutcome) :=
  ⟨{ source := art649
     methods := [.literal, .systematic]
     conclusion := "生产、进口重点管控新污染物清单中化学物质，或者使用该清单中化学物质生产产品的，应当遵守国务院生态环境主管部门会同有关部门制定的清单所明确的禁止、限制等环境风险管控措施；化学物质列入适用清单且属于上述行为而未遵守相应措施的，构成该义务的违反状态。"
     scopeNote := "仅核对第649条第2句对清单中化学物质的生产、进口及使用其生产产品的清单措施遵守义务；销售清单中化学物质的行为不在本句明列的三项行为内，不由本模型推定受本句义务约束（其他条款另行判断）。清单制定、调整及禁止、限制等具体措施属于外部规范与事实，模型不自行认定清单内容或措施类型。"
     assumptions := ["行为时适用的清单版本、化学物质是否列入、具体管控措施内容及是否遵守分别由外部事实核定；同一主体同时从事多项行为时按同一遵守义务判断。"]
     externalFacts := ["行为时适用的重点管控新污染物清单及其调整情况；化学物质是否列入该清单；清单明确的禁止、限制等环境风险管控措施内容及适用条件；是否生产、进口清单中化学物质或使用其生产产品；是否遵守上述措施。"] },
   fun l => ⟨listedNewPollutantRole l, listedNewPollutantDuty l,
     listedNewPollutantBreach l⟩⟩

theorem listed_new_pollutant_roles_iff (l : ListedNewPollutant) :
    (listedNewPollutantModel.expected l).roleTriggered = .established ↔
      l.producesListedSubstance = .established ∨
        l.importsListedSubstance = .established ∨
        l.usesListedSubstanceToProduceProduct = .established := by
  change listedNewPollutantRole l = .established ↔ _
  unfold listedNewPollutantRole
  rw [fs_or_eq_established_iff, fs_or_eq_established_iff]
  constructor
  · rintro ((hp | hi) | hu)
    · exact Or.inl hp
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hu)
  · rintro (hp | hi | hu)
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hu

theorem listed_new_pollutant_duty_iff (l : ListedNewPollutant) :
    (listedNewPollutantModel.expected l).dutyTriggered = .established ↔
      l.chemicalInApplicableList = .established ∧
        (l.producesListedSubstance = .established ∨
          l.importsListedSubstance = .established ∨
          l.usesListedSubstanceToProduceProduct = .established) := by
  change listedNewPollutantDuty l = .established ↔ _
  unfold listedNewPollutantDuty
  rw [FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨hlist, hrole⟩
    exact ⟨hlist, (listed_new_pollutant_roles_iff l).mp hrole⟩
  · rintro ⟨hlist, hroles⟩
    exact ⟨hlist, (listed_new_pollutant_roles_iff l).mpr hroles⟩

theorem listed_new_pollutant_breach_iff (l : ListedNewPollutant) :
    (listedNewPollutantModel.expected l).breach = .established ↔
      l.chemicalInApplicableList = .established ∧
        (l.producesListedSubstance = .established ∨
          l.importsListedSubstance = .established ∨
          l.usesListedSubstanceToProduceProduct = .established) ∧
        l.compliesWithRiskControlMeasures = .negated := by
  change listedNewPollutantBreach l = .established ↔ _
  unfold listedNewPollutantBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]
  constructor
  · rintro ⟨hduty, hnot⟩
    have hiff := (listed_new_pollutant_duty_iff l).mp hduty
    exact ⟨hiff.1, hiff.2, hnot⟩
  · rintro ⟨hlist, hroles, hnot⟩
    exact ⟨(listed_new_pollutant_duty_iff l).mpr ⟨hlist, hroles⟩, hnot⟩

/-- 生产、进口、使用清单中化学物质生产产品三项行为均不成立时，即使化学物质列入清单
且合规事实未核定为否定，本款义务与违反状态也不成立。 -/
theorem listed_new_pollutant_outside_roles_no_duty (l : ListedNewPollutant)
    (hp : l.producesListedSubstance = .negated)
    (hi : l.importsListedSubstance = .negated)
    (hu : l.usesListedSubstanceToProduceProduct = .negated) :
    (listedNewPollutantModel.expected l).roleTriggered = .negated ∧
    (listedNewPollutantModel.expected l).dutyTriggered = .negated ∧
    (listedNewPollutantModel.expected l).breach = .negated := by
  have hrole : listedNewPollutantRole l = .negated := by
    unfold listedNewPollutantRole
    rw [FactStatus.or_eq_negated_iff]
    exact ⟨by rw [FactStatus.or_eq_negated_iff]; exact ⟨hp, hi⟩, hu⟩
  have hduty : listedNewPollutantDuty l = .negated := by
    unfold listedNewPollutantDuty
    rw [hrole]
    cases l.chemicalInApplicableList <;> rfl
  refine ⟨hrole, hduty, ?_⟩
  change listedNewPollutantBreach l = .negated
  unfold listedNewPollutantBreach
  rw [hduty]
  rfl

/-- 清单是否列入该化学物质未核定时，不得推定本款义务或违反成立。 -/
theorem listed_new_pollutant_unknown_list (l : ListedNewPollutant)
    (hrole : (listedNewPollutantModel.expected l).roleTriggered = .established)
    (hlist : l.chemicalInApplicableList = .undetermined) :
    (listedNewPollutantModel.expected l).dutyTriggered = .undetermined ∧
    (listedNewPollutantModel.expected l).breach ≠ .established := by
  have hduty : listedNewPollutantDuty l = .undetermined := by
    unfold listedNewPollutantDuty
    have hrole' : listedNewPollutantRole l = .established := hrole
    rw [hlist, hrole']
    rfl
  constructor
  · exact hduty
  · intro hb
    have hb' : listedNewPollutantBreach l = .established := hb
    unfold listedNewPollutantBreach at hb'
    rw [hduty] at hb'
    exact (FactStatus.and_undetermined_not_established
      l.compliesWithRiskControlMeasures.not).2 hb'

/-- 已遵守清单环境风险管控措施时，违反状态不成立。 -/
theorem listed_new_pollutant_compliant (l : ListedNewPollutant)
    (hduty : (listedNewPollutantModel.expected l).dutyTriggered = .established)
    (hcomp : l.compliesWithRiskControlMeasures = .established) :
    (listedNewPollutantModel.expected l).breach = .negated := by
  change listedNewPollutantBreach l = .negated
  unfold listedNewPollutantBreach
  have hduty' : listedNewPollutantDuty l = .established := hduty
  rw [hduty', hcomp]
  decide

/-- 是否遵守清单措施未核定时，违反状态保持未定。 -/
theorem listed_new_pollutant_unknown_measure (l : ListedNewPollutant)
    (hduty : (listedNewPollutantModel.expected l).dutyTriggered = .established)
    (hcomp : l.compliesWithRiskControlMeasures = .undetermined) :
    (listedNewPollutantModel.expected l).breach = .undetermined := by
  change listedNewPollutantBreach l = .undetermined
  unfold listedNewPollutantBreach
  have hduty' : listedNewPollutantDuty l = .established := hduty
  rw [hduty', hcomp]
  decide

/-! ## 第 650 条与第 651 条：新化学物质环境管理登记申请与两类禁止 -/

@[legal_source] def art650p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 650, "2"⟩
  quotation := "生产、进口新化学物质的企业事业单位，应当在生产、进口前向国务院生态环境主管部门申请新化学物质环境管理登记。"

@[legal_source] def art651p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 651, "1"⟩
  quotation := "禁止无新化学物质环境管理登记证或者不按照新化学物质环境管理登记证的要求生产、进口新化学物质。禁止使用无新化学物质环境管理登记证的企业事业单位生产、进口的新化学物质生产产品。"

/-- 第 650 条与第 651 条共用的事实结构。前六项适用于生产、进口新化学物质及事前申请
义务；后四项适用于第 651 条第 2 句下游使用新化学物质生产产品。上游企业事业单位身份、
生产/进口行为及持证情况依第 2 句分别核定；下游使用者的自身持证情况并非该句要件，故不
单列。`appliedToEcologyDepartment` 与 `appliedBeforeProductionOrImport` 分别表示向
国务院生态环境主管部门提出申请与在生产、进口前提出申请。 -/
@[legal_model] structure NewChemicalConduct where
  isNewChemical : FactStatus
  actorIsEnterpriseOrInstitution : FactStatus
  producesOrImports : FactStatus
  appliedToEcologyDepartment : FactStatus
  appliedBeforeProductionOrImport : FactStatus
  hasRegistrationCertificate : FactStatus
  compliesWithCertificateRequirements : FactStatus
  usesChemicalToProduceProduct : FactStatus
  upstreamIsEnterpriseOrInstitution : FactStatus
  upstreamProducedOrImported : FactStatus
  upstreamHasCertificate : FactStatus

@[legal_model] structure RegistrationOutcome where
  dutyTriggered : FactStatus
  timelyApplication : FactStatus
  breach : FactStatus

@[legal_model] def registrationDuty (c : NewChemicalConduct) : FactStatus :=
  (c.isNewChemical.and c.actorIsEnterpriseOrInstitution).and c.producesOrImports

@[legal_model] def timelyRegistrationApplication (c : NewChemicalConduct) : FactStatus :=
  c.appliedToEcologyDepartment.and c.appliedBeforeProductionOrImport

@[legal_model] def registrationBreach (c : NewChemicalConduct) : FactStatus :=
  (registrationDuty c).and (timelyRegistrationApplication c).not

@[legal_model] def registrationApplication :
    LegalModel (NewChemicalConduct → RegistrationOutcome) :=
  ⟨{ source := art650p2
     methods := [.literal, .systematic]
     conclusion := "生产、进口新化学物质的企业事业单位，应当在生产、进口前向国务院生态环境主管部门申请新化学物质环境管理登记；负有该义务而未在生产、进口前向该部门提出申请的，构成事前申请义务的违反状态。"
     scopeNote := "仅核对第650条第2款的事前申请义务，不把提出申请等同于取得登记证，也不以已取得登记证替代事前申请要件。第1款“国家实行新化学物质环境管理登记制度”为制度宣示，未另设可判定私人义务。是否属于新化学物质、主体是否为企业事业单位、申请对象与时点由外部事实核定；本模型不判断登记审查程序或登记证内容。"
     assumptions := ["向国务院生态环境主管部门提出申请及在生产、进口前提出，作为两项独立外部事实；本模型按单一新化学物质的一次生产或进口行为核对。"]
     externalFacts := ["拟生产、进口的化学物质是否属于新化学物质；主体是否为企业事业单位；是否生产或进口该新化学物质；是否向国务院生态环境主管部门提出登记申请；申请是否在生产、进口前提出。"] },
   fun c => ⟨registrationDuty c, timelyRegistrationApplication c,
     registrationBreach c⟩⟩

theorem registration_duty_iff (c : NewChemicalConduct) :
    (registrationApplication.expected c).dutyTriggered = .established ↔
      c.isNewChemical = .established ∧
        c.actorIsEnterpriseOrInstitution = .established ∧
        c.producesOrImports = .established := by
  change registrationDuty c = .established ↔ _
  unfold registrationDuty
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨hnew, hact⟩, hprod⟩
    exact ⟨hnew, hact, hprod⟩
  · rintro ⟨hnew, hact, hprod⟩
    exact ⟨⟨hnew, hact⟩, hprod⟩

theorem registration_breach_iff (c : NewChemicalConduct) :
    (registrationApplication.expected c).breach = .established ↔
      (registrationApplication.expected c).dutyTriggered = .established ∧
        (c.appliedToEcologyDepartment = .negated ∨
          c.appliedBeforeProductionOrImport = .negated) := by
  change registrationBreach c = .established ↔
    registrationDuty c = .established ∧
      (c.appliedToEcologyDepartment = .negated ∨
        c.appliedBeforeProductionOrImport = .negated)
  unfold registrationBreach timelyRegistrationApplication
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      fs_and_eq_negated_iff]

/-- 在生产、进口前向国务院生态环境主管部门提出申请时，第650条事前申请义务的违反状态
不成立（即使尚未取得登记证，是否违反第651条另依第651条判断）。 -/
theorem registration_timely_application_satisfies (c : NewChemicalConduct)
    (htimely : timelyRegistrationApplication c = .established) :
    (registrationApplication.expected c).breach = .negated := by
  change registrationBreach c = .negated
  unfold registrationBreach
  exact fs_and_not_eq_negated_of_right (registrationDuty c)
    (timelyRegistrationApplication c) htimely

/-- 已提出申请但申请是否在生产、进口前提出未核定时，第650条违反状态保持未定。 -/
theorem registration_unknown_timing (c : NewChemicalConduct)
    (hduty : (registrationApplication.expected c).dutyTriggered = .established)
    (happ : c.appliedToEcologyDepartment = .established)
    (htime : c.appliedBeforeProductionOrImport = .undetermined) :
    (registrationApplication.expected c).breach = .undetermined := by
  change registrationBreach c = .undetermined
  unfold registrationBreach timelyRegistrationApplication
  have hduty' : registrationDuty c = .established := hduty
  rw [hduty', happ, htime]
  decide

/-- 化学物质不属于新化学物质时，第650条生产、进口前申请义务及违反状态均不成立。 -/
theorem registration_not_new_no_duty (c : NewChemicalConduct)
    (h : c.isNewChemical = .negated) :
    (registrationApplication.expected c).dutyTriggered = .negated ∧
    (registrationApplication.expected c).breach = .negated := by
  have hduty : registrationDuty c = .negated := by
    unfold registrationDuty
    rw [h]
    rfl
  constructor
  · exact hduty
  · change registrationBreach c = .negated
    unfold registrationBreach
    rw [hduty]
    rfl

/-- 生产、进口主体不是企业事业单位时，第650条事前申请义务及违反状态均不成立；
第651条对该主体的禁止另按第651条要件判断。 -/
theorem registration_non_enterprise_no_duty (c : NewChemicalConduct)
    (h : c.actorIsEnterpriseOrInstitution = .negated) :
    (registrationApplication.expected c).dutyTriggered = .negated ∧
    (registrationApplication.expected c).breach = .negated := by
  have hduty : registrationDuty c = .negated := by
    unfold registrationDuty
    rw [h]
    cases c.isNewChemical <;> cases c.producesOrImports <;> decide
  constructor
  · exact hduty
  · change registrationBreach c = .negated
    unfold registrationBreach
    rw [hduty]
    rfl

/-- 负有第650条事前申请义务但未在生产、进口前提出申请时，违反状态成立。 -/
theorem registration_late_application_breach (c : NewChemicalConduct)
    (hduty : (registrationApplication.expected c).dutyTriggered = .established)
    (_happ : c.appliedToEcologyDepartment = .established)
    (htime : c.appliedBeforeProductionOrImport = .negated) :
    (registrationApplication.expected c).breach = .established := by
  exact (registration_breach_iff c).mpr ⟨hduty, Or.inr htime⟩

/-! ## 第 651 条：无证或不按证生产、进口与下游使用禁止 -/

@[legal_model] structure ProhibitionOutcome where
  supplyBan : FactStatus
  downstreamUseBan : FactStatus

@[legal_model] def unlicensedSupplyBan (c : NewChemicalConduct) : FactStatus :=
  (c.isNewChemical.and c.producesOrImports).and
    ((c.hasRegistrationCertificate.not).or
      (c.compliesWithCertificateRequirements.not))

@[legal_model] def upstreamUnlicensedSource (c : NewChemicalConduct) : FactStatus :=
  ((c.upstreamIsEnterpriseOrInstitution.and c.upstreamProducedOrImported).and
    c.upstreamHasCertificate.not)

@[legal_model] def downstreamUseBan (c : NewChemicalConduct) : FactStatus :=
  ((c.isNewChemical.and c.usesChemicalToProduceProduct).and
    (upstreamUnlicensedSource c))

@[legal_model] def newChemicalProhibition :
    LegalModel (NewChemicalConduct → ProhibitionOutcome) :=
  ⟨{ source := art651p1
     methods := [.literal, .systematic]
     conclusion := "第1句禁止无新化学物质环境管理登记证或者不按照登记证要求生产、进口新化学物质；第2句禁止使用无登记证的企业事业单位生产、进口的新化学物质生产产品。第1句未限定主体为企业事业单位；第2句以新化学物质、下游使用其生产产品及上游企业事业单位无证生产或进口为要件。"
     scopeNote := "两句分别判断，不因一句不成立推出另一句成立。第1句不以主体为企业事业单位为要件，亦不细化登记证要求的具体证载事项；第2句不把下游使用者自身持有登记证列为要件。是否属于新化学物质、是否持证、是否按证要求及上游身份与行为事实均由外部证据核定。本模型不判断行政处罚、许可效力或其他法律责任。"
     assumptions := ["同一化学物质的生产、进口、上游持证与下游使用事实分别由外部证据核定；第1句“不按照登记证的要求”按整体遵守证载要求与否表示，不虚构具体证载事项清单。"]
     externalFacts := ["化学物质是否属于新化学物质；主体是否生产或进口该新化学物质；是否持有新化学物质环境管理登记证；是否按照登记证要求生产、进口；下游主体是否使用该新化学物质生产产品；上游主体是否为企业事业单位、是否生产或进口该物质以及是否持有登记证。"] },
   fun c => ⟨unlicensedSupplyBan c, downstreamUseBan c⟩⟩

theorem supply_ban_iff (c : NewChemicalConduct) :
    (newChemicalProhibition.expected c).supplyBan = .established ↔
      c.isNewChemical = .established ∧
        c.producesOrImports = .established ∧
        (c.hasRegistrationCertificate = .negated ∨
          c.compliesWithCertificateRequirements = .negated) := by
  change unlicensedSupplyBan c = .established ↔ _
  unfold unlicensedSupplyBan
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_or_eq_established_iff, fs_not_eq_established_iff,
      fs_not_eq_established_iff]
  constructor
  · rintro ⟨⟨hnew, hprod⟩, hfail⟩
    exact ⟨hnew, hprod, hfail⟩
  · rintro ⟨hnew, hprod, hfail⟩
    exact ⟨⟨hnew, hprod⟩, hfail⟩

theorem downstream_use_ban_iff (c : NewChemicalConduct) :
    (newChemicalProhibition.expected c).downstreamUseBan = .established ↔
      c.isNewChemical = .established ∧
        c.usesChemicalToProduceProduct = .established ∧
        c.upstreamIsEnterpriseOrInstitution = .established ∧
        c.upstreamProducedOrImported = .established ∧
        c.upstreamHasCertificate = .negated := by
  change downstreamUseBan c = .established ↔ _
  unfold downstreamUseBan upstreamUnlicensedSource
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_eq_established_iff]
  constructor
  · rintro ⟨⟨hnew, huse⟩, ⟨⟨hent, hprod⟩, hcert⟩⟩
    exact ⟨hnew, huse, hent, hprod, hcert⟩
  · rintro ⟨hnew, huse, hent, hprod, hcert⟩
    exact ⟨⟨hnew, huse⟩, ⟨⟨hent, hprod⟩, hcert⟩⟩

/-- 对象不属于新化学物质时，第651条生产、进口禁止不成立。 -/
theorem supply_ban_not_new (c : NewChemicalConduct)
    (h : c.isNewChemical = .negated) :
    (newChemicalProhibition.expected c).supplyBan = .negated := by
  change unlicensedSupplyBan c = .negated
  unfold unlicensedSupplyBan
  rw [h]
  rfl

/-- 已持有登记证并按照登记证要求生产、进口新化学物质时，第651条第1句禁止不成立。 -/
theorem supply_ban_certificate_compliant (c : NewChemicalConduct)
    (hnew : c.isNewChemical = .established)
    (hprod : c.producesOrImports = .established)
    (hcert : c.hasRegistrationCertificate = .established)
    (hcomp : c.compliesWithCertificateRequirements = .established) :
    (newChemicalProhibition.expected c).supplyBan = .negated := by
  change unlicensedSupplyBan c = .negated
  unfold unlicensedSupplyBan
  rw [hnew, hprod, hcert, hcomp]
  decide

/-- 新化学物质生产、进口已确定，但持证与否及是否按证要求均未核定时，第651条第1句
禁止状态保持未定，不得推定禁止成立。 -/
theorem supply_ban_unknown_certificate (c : NewChemicalConduct)
    (hnew : c.isNewChemical = .established)
    (hprod : c.producesOrImports = .established)
    (hcert : c.hasRegistrationCertificate = .undetermined)
    (hcomp : c.compliesWithCertificateRequirements = .undetermined) :
    (newChemicalProhibition.expected c).supplyBan = .undetermined := by
  change unlicensedSupplyBan c = .undetermined
  unfold unlicensedSupplyBan
  rw [hnew, hprod, hcert, hcomp]
  decide

/-- 上游企业事业单位持有登记证时，第651条第2句下游使用禁止不成立。 -/
theorem downstream_use_licensed_upstream_no_ban (c : NewChemicalConduct)
    (hcert : c.upstreamHasCertificate = .established) :
    (newChemicalProhibition.expected c).downstreamUseBan = .negated := by
  have hsource : upstreamUnlicensedSource c = .negated := by
    unfold upstreamUnlicensedSource
    rw [hcert]
    cases c.upstreamIsEnterpriseOrInstitution <;>
      cases c.upstreamProducedOrImported <;> decide
  change downstreamUseBan c = .negated
  unfold downstreamUseBan
  rw [hsource]
  cases c.isNewChemical <;> cases c.usesChemicalToProduceProduct <;> rfl

/-- 第651条第2句上游企业事业单位持证情况未核定时，下游使用禁止保持未定，不得推定
成立。 -/
theorem downstream_use_unknown_upstream_certificate (c : NewChemicalConduct)
    (hnew : c.isNewChemical = .established)
    (huse : c.usesChemicalToProduceProduct = .established)
    (hent : c.upstreamIsEnterpriseOrInstitution = .established)
    (hprod : c.upstreamProducedOrImported = .established)
    (hcert : c.upstreamHasCertificate = .undetermined) :
    (newChemicalProhibition.expected c).downstreamUseBan = .undetermined := by
  change downstreamUseBan c = .undetermined
  unfold downstreamUseBan upstreamUnlicensedSource
  rw [hnew, huse, hent, hprod, hcert]
  decide

/-- 第650条事前申请义务与第651条登记证禁止相互独立：企业事业单位已在新化学物质
生产、进口前向国务院生态环境主管部门提出登记申请，故第650条违反状态不成立；但在
未取得登记证时，第651条第1句禁止仍然成立。 -/
theorem timely_application_650_compliant_651_banned
    (c : NewChemicalConduct)
    (hduty : (registrationApplication.expected c).dutyTriggered = .established)
    (htimely : timelyRegistrationApplication c = .established)
    (hcert : c.hasRegistrationCertificate = .negated) :
    (registrationApplication.expected c).breach = .negated ∧
    (newChemicalProhibition.expected c).supplyBan = .established := by
  constructor
  · exact registration_timely_application_satisfies c htimely
  · have hiff := (registration_duty_iff c).mp hduty
    exact (supply_ban_iff c).mpr
      ⟨hiff.1, hiff.2.2, Or.inl hcert⟩

/-! ## 合成边界示例（非独立法律规则） -/

-- 第644条：活动落入但合规与防污未核定，不得推定违反成立。
example (r : RiskControl) (_hc : r.coveredActivity = .established)
    (hr : r.compliesWithStateRules = .undetermined)
    (hp : r.preventsPollution = .established) :
    (riskControl.expected r).breach ≠ .established := by
  intro hb
  have hneg : r.compliesWithStateRules = .negated ∨
      r.preventsPollution = .negated := (risk_control_breach_iff r).mp hb |>.2
  rcases hneg with h | h
  · rw [hr] at h; cases h
  · rw [hp] at h; cases h

-- 第647条：非企业事业单位不触发信息提供义务，即使调查开展且未提供。
example (s : InformationSurvey) (hent : s.isEnterpriseOrInstitution = .negated)
    (_hinv : s.investigationCarriedOut = .established) :
    (informationSurveyModel.expected s).breach = .negated := by
  have h := information_outside_scope s (Or.inl hent)
  exact h.2.2

-- 第649条：化学物质未列入清单时，不产生第2句清单措施遵守义务。
example (l : ListedNewPollutant) (hlist : l.chemicalInApplicableList = .negated)
    (_hprod : l.producesListedSubstance = .established) :
    (listedNewPollutantModel.expected l).breach = .negated := by
  change listedNewPollutantBreach l = .negated
  unfold listedNewPollutantBreach listedNewPollutantDuty
  rw [hlist]
  rfl

-- 第650条：未在行为前提出申请的企业事业单位触发违反；非企业事业单位不触发申请义务。
example (c : NewChemicalConduct) (hnew : c.isNewChemical = .established)
    (hent : c.actorIsEnterpriseOrInstitution = .established)
    (hprod : c.producesOrImports = .established)
    (htime : c.appliedBeforeProductionOrImport = .negated) :
    (registrationApplication.expected c).breach = .established := by
  have hduty : (registrationApplication.expected c).dutyTriggered = .established :=
    (registration_duty_iff c).mpr ⟨hnew, hent, hprod⟩
  exact (registration_breach_iff c).mpr ⟨hduty, Or.inr htime⟩

-- 第651条：无登记证生产新化学物质即落入第1句禁止，不要求证明未按证要求。
example (c : NewChemicalConduct) (hnew : c.isNewChemical = .established)
    (hprod : c.producesOrImports = .established)
    (hcert : c.hasRegistrationCertificate = .negated) :
    (newChemicalProhibition.expected c).supplyBan = .established := by
  exact (supply_ban_iff c).mpr ⟨hnew, hprod, Or.inl hcert⟩

end CnLaw.Semantics.Ecology.EcologicalCode.ChemicalSubstances
