import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《最高人民法院关于审理涉及刑事犯罪的民事纠纷案件若干问题的规定》（法释〔2026〕19号）

主法源：《最高人民法院关于审理涉及刑事犯罪的民事纠纷案件若干问题的规定》
（`法释〔2026〕19号`，2025-08-25 审判委员会第 1955 次会议通过，2026-09-22 施行，
已登记语料标识 `civil_criminal_overlap`，版本键 `"2025-08-25"`，2026-09-22 施行，全文 24 条）。
来源：`https://www.court.gov.cn/fabu/xiangqing/512441.html`（仓库 `corpus/civil_criminal_overlap.md`）。

阅读与核验导航：
1. **第 2 至 5 条（同一事实 vs 关联事实、民刑并行与严格中止门槛）**：
   区分同一事实与关联事实；非同一事实分别审理，仅在“基本事实必须以刑事结果为依据且刑事尚未审结”时中止。
2. **第 6、8 条（生效刑判事实免证推翻与双轨证明标准相对性定理）**：
   确立刑事诉讼证明标准与民事诉讼证明标准分离，未达刑事标准未认定不阻却民事达标认定。
3. **第 9、14 条（退赔扣减防双重受偿与非法集资中止执行）**；
4. **第 15 至 16 条（“刑不责 ≠ 民不责”受理与民事责任独立判定）**；
5. **第 17 至 20 条（涉刑合同效力相对性，破除“涉刑即无效”）**。

模型边界：本模块忠实刻画《法释〔2026〕19号》文本结构与逻辑关系，
不替代人民法院对个案“基本事实是否相同”“相反证据是否足以推翻”与“相对人是否有过错”之实质审查。
-/

namespace CnLaw.Semantics.Procedural.CivilCriminalOverlap.ParallelTrialAndOrderRelativity

open CnLaw CnLaw.LawSource CnLaw.Organization

/-! ## 一、第 2 至 5 条：同一事实、民刑并行分别审理与中止门槛 -/

/-- 第 2 条第 2 款：同一事实须同时满足当事人相同与基本事实相同。 -/
@[legal_model] def art2IsSameFact :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 2 "2"
       "本规定所称的同一事实，是指民事案件与刑事案件的当事人、基本事实相同的情形。"
     methods := [.literal]
     conclusion := "当事人相同且基本事实相同方构成第 2 条意义上的“同一事实”。"
     scopeNote := "仅核两项合取条件，不替代个案基本事实相同性的司法判断。" },
   fun sameParties sameBasicFacts => sameParties.and sameBasicFacts⟩

theorem art2_same_fact_iff (a b : FactStatus) :
    (art2IsSameFact.expected a b = .established ↔ a = .established ∧ b = .established) ∧
    (art2IsSameFact.expected a b = .negated ↔ a = .negated ∨ b = .negated) := by
  simp [art2IsSameFact, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 3–5 条并行审理与中止门控输出标签。 -/
@[legal_auxiliary "第3至5条民刑并行审理程序处置标签（非制定法独立枚举）"]
inductive ParallelTrialAction where
  | proceedInParallel
  | stayPendingCriminal
  | undeterminedProcedure
  deriving DecidableEq, Repr

/-- 第 3–5 条：基于关联非同一事实提起之民事诉讼应分别审理；
仅当“基本事实认定必须以刑事结果为依据”且“刑事尚未审结”时裁定中止。 -/
@[legal_model] def art3_5ParallelTrialAndStay :
    LegalModel (FactStatus → FactStatus → FactStatus → ParallelTrialAction) :=
  ⟨{ source := .inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 4 "1"
       "依照本规定第三条受理的民事案件，应当与有关的刑事案件分别审理，不受刑事诉讼程序的影响。但是，民事案件基本事实的认定必须以刑事案件的审理结果为依据，而刑事案件尚未审结的，依法裁定中止民事诉讼。中止诉讼的原因消除后，应当及时恢复诉讼。"
     supporting := [
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 3 "1"
         "当事人基于与涉嫌或者构成犯罪（以下简称构成犯罪）的行为有关联但非同一事实提起民事诉讼，具有下列情形之一的，人民法院应当依法受理：",
        .relatedProvision, "第 3 条确立关联非同一事实依法受理范围。"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 5 "1"
         "民事案件审理过程中，当事人以刑事受案回执等为依据申请中止民事诉讼，人民法院经审查不符合中止诉讼条件的，不予支持。",
        .relatedProvision, "第 5 条第 1 款否定仅凭刑事受案回执申请中止。"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 5 "2"
         "民事案件审理过程中，有关机关以其对民事案件所涉事实已经刑事立案为由，要求将案件移送其处理的，人民法院应当认真审查。经审查认为，民事案件与刑事案件不属于同一事实的，应当告知有关机关情况及理由并继续审理，符合本规定第四条第一款但书规定情形的，依法裁定中止民事诉讼。",
        .relatedProvision, "第 5 条第 2 款阻断以刑事立案不当阻滞关联民事审理。"⟩]
     methods := [.literal, .systematic]
     conclusion := "仅在确认属关联非同一事实的前提下，基本事实必须依赖未审结刑事结果时裁定中止，任一中止前提被否定时应当继续并行审理，存在待查且无否定时保持待定；若属同一事实或同一事实状态待查，则输出 `.undeterminedProcedure`（超出第 4 条适用范围）。"
     scopeNote := "仅适用于已按第 3 条受理的关联非同一事实民事案件；同一事实情形不直接落入并行审理。" },
   fun isSameFact dependsOnCriminalResult criminalNotConcluded =>
     match isSameFact with
     | .established | .undetermined => .undeterminedProcedure
     | .negated =>
       match dependsOnCriminalResult.and criminalNotConcluded with
       | .established => .stayPendingCriminal
       | .negated => .proceedInParallel
       | .undetermined => .undeterminedProcedure⟩

theorem art4_parallel_trial_and_stay_iff :
    art3_5ParallelTrialAndStay.expected .negated .established .established = .stayPendingCriminal ∧
    art3_5ParallelTrialAndStay.expected .negated .negated .established = .proceedInParallel ∧
    art3_5ParallelTrialAndStay.expected .negated .established .negated = .proceedInParallel ∧
    art3_5ParallelTrialAndStay.expected .established .established .established = .undeterminedProcedure ∧
    art3_5ParallelTrialAndStay.expected .undetermined .established .established = .undeterminedProcedure ∧
    art3_5ParallelTrialAndStay.expected .negated .undetermined .established = .undeterminedProcedure := by
  decide

/-! ## 二、第 6、8 条：生效刑判事实免证推翻与双轨证明标准相对性 -/

/-- 第 6 条：生效刑事裁判已认定事实免证（有足以推翻相反证据除外）；
推翻定罪量刑事实时须函告原法院，原判认为无误时报请共同上级法院审查。 -/
@[legal_model] def art6CriminalJudgmentFactBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 6 "1"
       "已为生效刑事裁判所认定的事实，当事人在有关民事诉讼中无须举证证明，但是有相反证据足以推翻的除外。"
     supporting := [
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 6 "2"
         "在民事诉讼过程中，当事人提供相反证据，足以推翻生效刑事裁判所认定的据以定罪量刑的事实的，审理民事案件的人民法院应当及时将有关情况函告作出生效刑事裁判的人民法院。",
        .relatedProvision, "第 2 款确立函告原刑事法院义务。"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 6 "3"
         "前款情形下，作出生效刑事裁判的人民法院认为原判并无错误的，审理民事案件的人民法院应当报请共同的上级人民法院审查处理。",
        .relatedProvision, "第 3 款确立报请共同上级法院审查处理机制。"⟩]
     methods := [.literal]
     conclusion := "返回（免证绑定，须函告原法院，须报请共同上级法院）三元组。"
     scopeNote := "不替代对相反证据证明力是否“足以推翻”的事实认定。" },
   fun rebuttedByContraryEvidence isConvictionFact origCourtSeesNoError =>
     let binding := rebuttedByContraryEvidence.not
     let notifyOrig := rebuttedByContraryEvidence.and isConvictionFact
     let reportSuperior := notifyOrig.and origCourtSeesNoError
     (binding, notifyOrig, reportSuperior)⟩

theorem art6_fact_binding_and_escalation_verified :
    art6CriminalJudgmentFactBinding.expected .negated .established .established =
      (.established, .negated, .negated) ∧
    art6CriminalJudgmentFactBinding.expected .established .established .negated =
      (.negated, .established, .negated) ∧
    art6CriminalJudgmentFactBinding.expected .established .established .established =
      (.negated, .established, .established) ∧
    art6CriminalJudgmentFactBinding.expected .established .negated .established =
      (.negated, .negated, .negated) := by
  decide

/-- 第 8 条（双轨证明标准相对性核心）：
因未达刑事诉讼证明标准而未在生效刑事裁判认定的事实，在民事诉讼中达到民事证明标准的，可以依法认定。 -/
@[legal_model] def art8ProofStandardRelativity :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 8 "1"
       "因未达到刑事诉讼证明标准而在生效刑事裁判中未予认定的事实，在有关民事案件审理过程中，经审查认为达到民事诉讼证明标准的，可以依法予以认定。"
     methods := [.literal]
     conclusion := "证明“刑事未达标未认定”与“民事达标可认定”相互独立：只要刑事未认定确因未达刑事证明标准，且民事经审查达到民事证明标准，即可依法认定。"
     scopeNote := "直接支撑法秩序相对性与双轨证明标准分离，不推论其他排除情形。" },
   fun criminalNotProvenDueToStandard civilStandardMet =>
     criminalNotProvenDueToStandard.and civilStandardMet⟩

theorem art8_proof_standard_relativity_iff (c m : FactStatus) :
    (art8ProofStandardRelativity.expected c m = .established ↔
      c = .established ∧ m = .established) ∧
    (art8ProofStandardRelativity.expected c m = .negated ↔
      c = .negated ∨ m = .negated) := by
  simp [art8ProofStandardRelativity, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

/-! ## 三、第 9、14、15–16 条：退赔扣减、非法集资中止执行与“刑不责不排除民责” -/

/-- 第 9 条：向刑事被告人以外其他主体请求民事赔偿或民事执行中，应支持扣减已获刑事退赔部分。 -/
@[legal_model] def art9CivilDeductionSupported :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 9 "1"
       "当事人依照本规定第三条提起民事诉讼，请求刑事被告人以外的其他主体承担民事责任，对方当事人主张在民事裁判中相应扣减已经通过刑事追缴、责令退赔等方式返还或者获得赔偿的部分的，人民法院依法予以支持。"
     supporting := [
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 9 "2"
         "民事裁判生效后，被执行人主张在民事执行程序中相应扣减已经通过刑事追缴、责令退赔等方式返还或者获得赔偿的部分的，人民法院依法予以支持。",
        .relatedProvision, "第 2 款同步覆盖执行程序扣减。"⟩]
     methods := [.literal]
     conclusion := "存在经刑事追缴或责令退赔返还/获赔之部分且对方当事人（裁判阶段）或被执行人（执行阶段）主张扣减的，依法予以支持。"
     scopeNote := "第 9 条第 1 款适用于依照第 3 条请求刑事被告人以外其他主体的诉讼，第 2 款适用于生效民事裁判的执行程序；本函数仅核扣减请求支持条件，不计算具体扣减金额。" },
   fun recoveredInCriminal deductionClaimed => recoveredInCriminal.and deductionClaimed⟩

theorem art9_civil_deduction_iff (a b : FactStatus) :
    (art9CivilDeductionSupported.expected a b = .established ↔ a = .established ∧ b = .established) ∧
    (art9CivilDeductionSupported.expected a b = .negated ↔ a = .negated ∨ b = .negated) := by
  simp [art9CivilDeductionSupported, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 14 条：民事执行发现属非法集资等犯罪部分事实须中止执行并移送，已执行部分在刑事扣减。 -/
@[legal_model] def art14IllegalFundraisingExecStay :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 14 "1"
       "人民法院在执行民事裁判过程中，发现案件事实属于非法集资等犯罪的部分事实的，应当裁定中止执行，并及时将有关材料移送办理刑事案件的机关。生效刑事裁判将有关民事裁判的申请执行人认定为集资参与人等的，按照刑事裁判执行，民事裁判终结执行。民事裁判已经执行的部分，应当在刑事裁判或者刑事执行程序中相应扣减。"
     methods := [.literal]
     conclusion := "返回（中止执行条件状态，已执行部分扣减条件状态）二元组。"
     scopeNote := "仅建模中止执行触发条件与已执行部分扣减条件；移送材料及生效刑判认定申请执行人为集资参与人等后按刑判执行并终结民事执行，按第 14 条原文衔接，未设独立输出分量。" },
   fun isPartOfFundraisingCrime hasExecutedPortion =>
     (isPartOfFundraisingCrime, isPartOfFundraisingCrime.and hasExecutedPortion)⟩

theorem art14_fundraising_exec_stay_iff (a b : FactStatus) :
    (art14IllegalFundraisingExecStay.expected a b).1 = a ∧
    ((art14IllegalFundraisingExecStay.expected a b).2 = .established ↔
      a = .established ∧ b = .established) := by
  simp [art14IllegalFundraisingExecStay, FactStatus.and_eq_established_iff]

/-- 第 15 条：依法不予追究刑事责任的四类情形（不立案或撤案 / 不起诉 / 无罪或不负刑责 / 其他）。 -/
@[legal_model] def art15NoCriminalLiabilityCivilProceeds :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 15 "1"
       "具有下列依法不予追究刑事责任的情形之一，当事人基于同一事实提起民事诉讼的，人民法院应当依法受理："
     supporting := [
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 15 "1.1"
         "（一）有关机关决定不立案或者撤销案件的；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 15 "1.2"
         "（二）人民检察院决定不起诉的；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 15 "1.3"
         "（三）生效裁判宣告被告人无罪或者不负刑事责任的；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 15 "1.4"
         "（四）不予追究刑事责任的其他情形。", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 16 "1"
         "在刑事诉讼过程中，被害人或者其法定代理人、近亲属提起附带民事诉讼，人民法院经审理认定被告人的行为不构成犯罪的，可以对附带民事诉讼进行调解；经调解不能达成协议的，可以一并作出刑事附带民事判决，有关民事责任的承担依照民法典等法律的规定确定。",
        .relatedProvision, "第 16 条同步打通附带民事诉讼认定不构成犯罪后调解或一并判决路径。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在第 15 条第 1 款前提下（当事人基于同一事实提起民事诉讼），存在任一依法不予追究刑事责任情形时，人民法院应当依法受理；民事责任另依《民法典》等法律确定。"
     scopeNote := "仅建模第 15 条第 1 款四项受理情形（第 15 条第 2 款“部分事实”与第 16 条附带民诉调解或一并判决作伴随条文引据），不预判民事责任必然成立。" },
   fun noFilingOrRevoked nonPros acquittedOrExempt otherBar =>
     noFilingOrRevoked.or (nonPros.or (acquittedOrExempt.or otherBar))⟩

theorem art15_civil_proceeds_iff (a b c d : FactStatus) :
    (art15NoCriminalLiabilityCivilProceeds.expected a b c d = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨ d = .established) ∧
    (art15NoCriminalLiabilityCivilProceeds.expected a b c d = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated) := by
  simp [art15NoCriminalLiabilityCivilProceeds, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff]

/-! ## 四、第 17 至 20 条：涉刑合同效力相对性 -/

/-- 第 18–20 条涉刑合同效力分类输出标签。 -/
@[legal_auxiliary "第18至20条涉刑合同效力结果标签（非制定法独立枚举）"]
inductive ContractValidityOutcome where
  | validAgainstOrg
  | validWithPossibleReduction
  | notEffectiveAgainstOrgAbsentRatification
  | noEffectNoFaultNoCompensation
  | noEffectPossibleFaultCompensation
  | undeterminedOutcome
  deriving DecidableEq, Repr

/-- 第 18–20 条涉刑合同分类场景标签（全部采用三值 `FactStatus` 防待查坍缩）。 -/
@[legal_auxiliary "第18至20条涉刑合同情形分类标签（非制定法独立枚举）"]
inductive CriminalContractCase where
  | maliciousCollusion (ratified : FactStatus)
  | fraudWithAuthorizedOrApparentAgency
  | fraudUnauthorizedNotApparent (orgOrOtherAtFault : FactStatus)
  | embezzlementOrMisappropriation (counterpartyAtFaultForLoss : FactStatus)
  deriving DecidableEq, Repr

/-- 第 17–20 条：破除“涉刑即无效”，分轨处理恶意串通、诈骗代理与职务侵占/挪用资金。 -/
@[legal_model] def art17_20CriminalContractValidity :
    LegalModel (CriminalContractCase → ContractValidityOutcome) :=
  ⟨{ source := .inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 19 "1"
       "行为人以法人、非法人组织或者他人名义订立合同的行为构成诈骗、合同诈骗、骗取贷款等犯罪，相对人请求未构成犯罪的法人、非法人组织或者他人承担民事责任的，人民法院应当区分以下情形处理："
     supporting := [
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 17 "1"
         "行为人订立合同的行为构成犯罪的，有关合同的效力以及是否对被代理人等发生效力应当依照民法典的规定认定。",
        .relatedProvision, "第 17 条确立涉刑合同效力依《民法典》认定原则。"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 18 "1"
         "法定代表人、负责人或者代理人与相对人恶意串通，以法人、非法人组织的名义订立合同，损害法人、非法人组织合法权益构成犯罪，当事人援引民法典第一百五十四条关于恶意串通的规定主张合同无效的，人民法院不予支持。",
        .relatedProvision, "第 18 条第 1 款驳回援引《民法典》第 154 条主张合同无效。"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 18 "2"
         "对前款规定的合同，相对人主张该合同对法人、非法人组织发生效力的，人民法院不予支持，但是该法人、非法人组织追认的除外。",
        .relatedProvision, "第 18 条第 2 款明确恶意串通合同未经追认不对法人、非法人组织发生效力。"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 19 "1.2"
         "（二）行为人订立合同的行为属于无权代理且不构成表见代理，相对人主张该合同对法人、非法人组织或者他人发生效力并由其承担违约责任的，不予支持；该法人、非法人组织或者他人有过错的，可以参照民法典第一百五十七条的规定判决其承担相应的赔偿责任。",
        .relatedProvision, "第 19 条第 1 款第（二）项确立无权非表见代理下基于过错的酌情赔偿门控。"⟩,
       ⟨.inEdition ⟨"civil_criminal_overlap", "2025-08-25"⟩ 20 "1"
         "行为人以法人、非法人组织的名义订立合同，将取得的财物非法占有或者挪用，被生效刑事裁判认定为职务侵占、挪用资金等犯罪，相对人主张该合同对法人、非法人组织发生效力并由其承担违约责任的，人民法院依法予以支持。相对人对损失的发生有过错的，可以减少相应的损失赔偿额。",
        .relatedProvision, "第 20 条确认职务侵占/挪用资金合同对法人、非法人组织发生效力。"⟩]
     methods := [.literal, .systematic]
     conclusion := "恶意串通不依《民法典》第 154 条判无效，获追认对组织生效、未追认不对组织生效；诈骗类有权/表见代理对法人、非法人组织或他人发生效力，无权非表见代理不发生效力且仅在该主体有过错时可以参照《民法典》第 157 条判赔；职务侵占/挪用资金合同对组织生效，相对人对损失发生有过错的可以减赔；任一关键事实待查输出 `.undeterminedOutcome`。"
     scopeNote := "第 18 条第 3 款连带赔偿责任与第 19 条第 1 款第（一）项违约责任另依条文适用；不替代《民法典》表见代理及过错程度的具体审查。" },
   fun c =>
     match c with
     | .maliciousCollusion .established => .validAgainstOrg
     | .maliciousCollusion .negated => .notEffectiveAgainstOrgAbsentRatification
     | .maliciousCollusion .undetermined => .undeterminedOutcome
     | .fraudWithAuthorizedOrApparentAgency => .validAgainstOrg
     | .fraudUnauthorizedNotApparent .established => .noEffectPossibleFaultCompensation
     | .fraudUnauthorizedNotApparent .negated => .noEffectNoFaultNoCompensation
     | .fraudUnauthorizedNotApparent .undetermined => .undeterminedOutcome
     | .embezzlementOrMisappropriation .negated => .validAgainstOrg
     | .embezzlementOrMisappropriation .established => .validWithPossibleReduction
     | .embezzlementOrMisappropriation .undetermined => .undeterminedOutcome⟩

theorem art19_20_contract_validity_verified :
    art17_20CriminalContractValidity.expected (.maliciousCollusion .established) = .validAgainstOrg ∧
    art17_20CriminalContractValidity.expected (.maliciousCollusion .negated) = .notEffectiveAgainstOrgAbsentRatification ∧
    art17_20CriminalContractValidity.expected (.maliciousCollusion .undetermined) = .undeterminedOutcome ∧
    art17_20CriminalContractValidity.expected .fraudWithAuthorizedOrApparentAgency = .validAgainstOrg ∧
    art17_20CriminalContractValidity.expected (.fraudUnauthorizedNotApparent .established) = .noEffectPossibleFaultCompensation ∧
    art17_20CriminalContractValidity.expected (.fraudUnauthorizedNotApparent .negated) = .noEffectNoFaultNoCompensation ∧
    art17_20CriminalContractValidity.expected (.fraudUnauthorizedNotApparent .undetermined) = .undeterminedOutcome ∧
    art17_20CriminalContractValidity.expected (.embezzlementOrMisappropriation .negated) = .validAgainstOrg ∧
    art17_20CriminalContractValidity.expected (.embezzlementOrMisappropriation .established) = .validWithPossibleReduction ∧
    art17_20CriminalContractValidity.expected (.embezzlementOrMisappropriation .undetermined) = .undeterminedOutcome := by
  decide

theorem anchor_locations :
    art2IsSameFact.provision.article = .ordinary 2 ∧
    art3_5ParallelTrialAndStay.provision.article = .ordinary 4 ∧
    (art3_5ParallelTrialAndStay.supporting.map (fun s => s.provision.article)) =
      [.ordinary 3, .ordinary 5, .ordinary 5] ∧
    art6CriminalJudgmentFactBinding.provision.article = .ordinary 6 ∧
    (art6CriminalJudgmentFactBinding.supporting.map (fun s => s.provision.article)) =
      [.ordinary 6, .ordinary 6] ∧
    art8ProofStandardRelativity.provision.article = .ordinary 8 ∧
    art9CivilDeductionSupported.provision.article = .ordinary 9 ∧
    (art9CivilDeductionSupported.supporting.map (fun s => s.provision.article)) =
      [.ordinary 9] ∧
    art14IllegalFundraisingExecStay.provision.article = .ordinary 14 ∧
    art15NoCriminalLiabilityCivilProceeds.provision.article = .ordinary 15 ∧
    (art15NoCriminalLiabilityCivilProceeds.supporting.map (fun s => s.provision.article)) =
      [.ordinary 15, .ordinary 15, .ordinary 15, .ordinary 15, .ordinary 16] ∧
    art17_20CriminalContractValidity.provision.article = .ordinary 19 ∧
    (art17_20CriminalContractValidity.supporting.map (fun s => s.provision.article)) =
      [.ordinary 17, .ordinary 18, .ordinary 18, .ordinary 19, .ordinary 20] := by
  decide

end CnLaw.Semantics.Procedural.CivilCriminalOverlap.ParallelTrialAndOrderRelativity
