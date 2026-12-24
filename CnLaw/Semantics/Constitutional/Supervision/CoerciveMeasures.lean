import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国监察法》调查措施（2024-12-25修正，2025-06-01施行）

法源：全国人大法律法规数据库公布的《中华人民共和国监察法》（2024修正）第19—33条文本（核对日期 2026-12-15）。
官方公开来源：国家法律法规数据库 https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
全国骨架：`CnLawNational.S.Constitutional.S043`（`cn_02_043`，施行日 2025-06-01）。

本模块按章/专题建模第19—33条中的调查措施，并联核同法第46、50条与管护衔接的明文规定：
- 第19—22条：谈话、函询、讯问、强制到案、询问；
- 第23条：责令候查的适用情形、五项义务及违反后依法留置；
- 第24条：留置的对象、证据条件、四类情形、审批及涉案人员适用；
- 第25条：管护的对象、安全风险与审批，以及送留置场所的24小时上限；
- 第46条：管护措施须按规定的权限和程序经监察机关主要负责人批准；采取管护后七日以内作出留置或者解除管护的决定，特殊情况下延长一日至三日；
- 第50条：管护、留置后二十四小时以内通知（有碍调查情形除外）、变更申请三日内决定、饮食休息安全保障与笔录签名、管护留置折抵刑期；
- 第26条：查询、冻结及查明无关后三日内解除冻结退还；
- 第27—30条：搜查、调取查封扣押、勘验检查、调查实验与鉴定；
- 第31条：技术调查措施的批准、种类对象、自签发之日起三个月以内有效、延长每次不超过三个月及及时解除；
- 第32条：通缉及超出本行政区域报请上级决定；
- 第33条：限制出境及及时解除。

建模边界：使用精确自然数与三值事实，不估算实际日期或审批结果；开放概念（严重、重大安全风险、必要、情节严重、复杂疑难等）由外部事实核定；“依照规定”“依法”“按照国家有关规定”等外部规范条件分别保留为外部事实。第25条管护的决定期限、通知、变更与折抵按第46、50条现行明文建模，不再把后条明文规定当作第25条文本缺位；配套监察法规与实施细则未在本次任务法源文本范围内，须另行核查。全部定理仅用于防误报与结构核对，不作为缺陷入库，待法学复核。
-/

namespace CnLaw.Semantics.Constitutional.Supervision.CoerciveMeasures

open CnLaw CnLaw.Organization CnLaw.Interpretation

/-! ## 公共证明辅助（非独立法律判断） -/

@[legal_auxiliary "三值析取成立的充要条件，供本条多条件规则的证明复用"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的充要条件，供违反义务规则复用"]
private theorem not_established_iff_negated (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "可判定命题转为三值事实时保持真值，供期间边界证明复用"]
private theorem ofBool_established (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [FactStatus.ofBool, h]

@[legal_auxiliary "三值合取否定的充要条件，供折抵等否定条件复用"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取列表被否定的充要条件，供多项义务违反判断复用"]
private theorem all_negated_iff : ∀ xs : List FactStatus,
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
  intro xs
  induction xs with
  | nil => simp [FactStatus.all]
  | cons a xs ih =>
      have hmem : (∃ x ∈ a :: xs, x = .negated) ↔
          a = .negated ∨ ∃ x ∈ xs, x = .negated := by
        simp [List.mem_cons, eq_comm]
      rw [hmem, ← ih]
      change (FactStatus.and a (FactStatus.all xs) = .negated ↔
        a = .negated ∨ FactStatus.all xs = .negated)
      cases ha : a <;> cases hxs : FactStatus.all xs <;>
        simp [FactStatus.and]

@[legal_auxiliary "三值合取列表保留未定的充要条件，供多项义务缺证判断复用"]
private theorem all_undetermined_iff : ∀ xs : List FactStatus,
    FactStatus.all xs = .undetermined ↔
      (∀ x ∈ xs, x ≠ .negated) ∧ ∃ x ∈ xs, x = .undetermined := by
  intro xs
  have hState : (FactStatus.all xs = .undetermined) ↔
      FactStatus.all xs ≠ .established ∧ FactStatus.all xs ≠ .negated := by
    cases FactStatus.all xs <;> simp
  rw [hState]
  constructor
  · rintro ⟨hne, hnn⟩
    have hNoNeg : ∀ x ∈ xs, x ≠ .negated := by
      intro x hx hxEq
      exact hnn ((all_negated_iff xs).mpr ⟨x, hx, hxEq⟩)
    refine ⟨hNoNeg, ?_⟩
    by_cases hExists : ∃ x ∈ xs, x = .undetermined
    · exact hExists
    · have hAllEst : ∀ x ∈ xs, x = .established := by
        intro x hx
        cases x with
        | established => rfl
        | negated => exact absurd rfl (hNoNeg .negated hx)
        | undetermined => exact absurd ⟨.undetermined, hx, rfl⟩ hExists
      exact absurd ((FactStatus.all_eq_established_iff xs).mpr hAllEst) hne
  · rintro ⟨hNoNeg, x, hx, hxUnd⟩
    constructor
    · intro hEst
      have hxEst := (FactStatus.all_eq_established_iff xs).mp hEst x hx
      rw [hxUnd] at hxEst
      cases hxEst
    · intro hNeg
      obtain ⟨y, hy, hyNeg⟩ := (all_negated_iff xs).mp hNeg
      exact hNoNeg y hy hyNeg

/-! ## 第19条：谈话、函询 -/

@[legal_source] def art19Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 19, "1"⟩
  quotation := "对可能发生职务违法的监察对象，监察机关按照管理权限，可以直接或者委托有关机关、人员进行谈话，或者进行函询，要求说明情况。"

/-- 第19条三类事实：可能发生职务违法的监察对象、按照管理权限、直接或委托。 -/
@[legal_model] structure TalkInquiryFacts where
  possibleDutyViolation : FactStatus
  withinManagementAuthority : FactStatus
  directOrEntrusted : FactStatus

@[legal_model] def talkOrInquiry (f : TalkInquiryFacts) : FactStatus :=
  FactStatus.all [f.possibleDutyViolation, f.withinManagementAuthority, f.directOrEntrusted]

@[legal_model] def talkOrInquiryRule : LegalModel (TalkInquiryFacts → FactStatus) :=
  ⟨{ source := art19Text, methods := [.literal]
     conclusion := "谈话或函询适用于可能发生职务违法的监察对象，须按管理权限由监察机关直接或委托有关机关、人员进行。"
     scopeNote := "仅核对第19条措施启动条件，不判断实际谈话、函询内容或后续处置。"
     externalFacts := ["监察对象身份、可能发生职务违法、管理权限归属、直接或委托事实。"] },
   talkOrInquiry⟩

/-- 防误报；不作为缺陷入库；待法学复核。三项条件均成立才符合第19条建模条件。 -/
theorem talkOrInquiry_iff (f : TalkInquiryFacts) :
    talkOrInquiryRule.expected f = .established ↔
      f.possibleDutyViolation = .established ∧
      f.withinManagementAuthority = .established ∧
      f.directOrEntrusted = .established := by
  simp [talkOrInquiryRule, talkOrInquiry, FactStatus.all_eq_established_iff]

/-! ## 第20条：谈话与讯问 -/

@[legal_source] def art20p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 20, "1"⟩
  quotation := "在调查过程中，对涉嫌职务违法的被调查人，监察机关可以进行谈话，要求其就涉嫌违法行为作出陈述，必要时向被调查人出具书面通知。"

@[legal_source] def art20p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 20, "2"⟩
  quotation := "对涉嫌贪污贿赂、失职渎职等职务犯罪的被调查人，监察机关可以进行讯问，要求其如实供述涉嫌犯罪的情况。"

/-- 第20条区分职务违法谈话与职务犯罪讯问；书面通知只在必要时出具。 -/
@[legal_model] structure InterviewFacts where
  suspectedDutyViolation : FactStatus
  suspectedDutyCrime : FactStatus
  noticeNeeded : FactStatus
  noticeIssued : FactStatus

@[legal_model] def mayTalk (f : InterviewFacts) : FactStatus := f.suspectedDutyViolation

@[legal_model] def mayInterrogate (f : InterviewFacts) : FactStatus := f.suspectedDutyCrime

/-- 必要时出具书面通知的义务满足状态；不必出具时视为不触发。 -/
@[legal_model] def writtenNoticeCompliance (f : InterviewFacts) : FactStatus :=
  f.noticeNeeded.not.or f.noticeIssued

@[legal_model] def interviewResult (f : InterviewFacts) : FactStatus × FactStatus × FactStatus :=
  (mayTalk f, mayInterrogate f, writtenNoticeCompliance f)

@[legal_model] def interviewRule :
    LegalModel (InterviewFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art20p1, methods := [.literal, .systematic]
     supporting := [⟨art20p2, .relatedProvision, "同一条第二款另列职务犯罪讯问，不以谈话条件替代。"⟩]
     conclusion := "第1款谈话针对涉嫌职务违法的被调查人，必要时书面通知；第2款讯问针对涉嫌贪污贿赂、失职渎职等职务犯罪的被调查人。"
     scopeNote := "只核谈话、讯问及书面通知条件，不判断讯问程序、供述真实性与证据能力。"
     assumptions := ["书面通知按必要时是否出具核对，不把通知作为谈话的一般前置条件。"]
     externalFacts := ["调查过程中、被调查人身份、涉嫌职务违法或职务犯罪性质、是否需要书面通知及是否出具。"] },
   interviewResult⟩

/-- 防误报；不作为缺陷入库；待法学复核。谈话以职务违法涉嫌为条件，讯问以职务犯罪涉嫌为条件。 -/
theorem interviewModes_iff (f : InterviewFacts) :
    ((interviewRule.expected f).1 = .established ↔
      f.suspectedDutyViolation = .established) ∧
    ((interviewRule.expected f).2.1 = .established ↔
      f.suspectedDutyCrime = .established) := by
  constructor <;> rfl

/-- 防误报；不作为缺陷入库；待法学复核。必要时已出具书面通知即满足；不需通知时不触发该义务。 -/
theorem writtenNotice_iff (f : InterviewFacts) :
    (interviewRule.expected f).2.2 = .established ↔
      f.noticeNeeded = .negated ∨ f.noticeIssued = .established := by
  cases h1 : f.noticeNeeded <;> cases h2 : f.noticeIssued <;>
    simp [interviewRule, interviewResult, writtenNoticeCompliance, h1, h2,
      FactStatus.not, FactStatus.or] <;> decide

/-! ## 第21条：强制到案 -/

@[legal_source] def art21Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 21, "1"⟩
  quotation := "监察机关根据案件情况，经依法审批，可以强制涉嫌严重职务违法或者职务犯罪的被调查人到案接受调查。"

@[legal_model] structure CompelledAppearanceFacts where
  caseCircumstances : FactStatus
  approved : FactStatus
  seriousDutyViolationOrCrime : FactStatus
  investigatedPerson : FactStatus

@[legal_model] def compelledAppearance (f : CompelledAppearanceFacts) : FactStatus :=
  FactStatus.all [f.caseCircumstances, f.approved, f.seriousDutyViolationOrCrime,
    f.investigatedPerson]

@[legal_model] def compelledAppearanceRule :
    LegalModel (CompelledAppearanceFacts → FactStatus) :=
  ⟨{ source := art21Text, methods := [.literal]
     conclusion := "强制到案须符合案件情况、依法审批、对象为涉嫌严重职务违法或职务犯罪的被调查人。"
     scopeNote := "仅核第21条启动条件，不判断强制到案的执行方式、期限或救济。"
     externalFacts := ["案件情况、审批事实、被调查人身份及其涉嫌严重职务违法或职务犯罪性质。"] },
   compelledAppearance⟩

/-- 防误报；不作为缺陷入库；待法学复核。四项条件均成立才符合第21条建模条件。 -/
theorem compelledAppearance_iff (f : CompelledAppearanceFacts) :
    compelledAppearanceRule.expected f = .established ↔
      f.caseCircumstances = .established ∧ f.approved = .established ∧
      f.seriousDutyViolationOrCrime = .established ∧
      f.investigatedPerson = .established := by
  simp [compelledAppearanceRule, compelledAppearance, FactStatus.all_eq_established_iff]

/-! ## 第22条：询问证人等人员 -/

@[legal_source] def art22Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 22, "1"⟩
  quotation := "在调查过程中，监察机关可以询问证人等人员。"

@[legal_model] structure WitnessQuestionFacts where
  inInvestigation : FactStatus
  withinWitnessOrOtherPersonnel : FactStatus

@[legal_model] def mayQuestionWitness (f : WitnessQuestionFacts) : FactStatus :=
  FactStatus.all [f.inInvestigation, f.withinWitnessOrOtherPersonnel]

@[legal_model] def witnessQuestionRule :
    LegalModel (WitnessQuestionFacts → FactStatus) :=
  ⟨{ source := art22Text, methods := [.literal]
     conclusion := "调查过程中可以询问证人等人员；等人员的外延由外部事实核定，不自行扩张或限缩。"
     scopeNote := "仅核启动条件，不判断询问程序、证人保护或证言采信。"
     externalFacts := ["调查过程中及对象属于证人等人员。"] }, mayQuestionWitness⟩

/-- 防误报；不作为缺陷入库；待法学复核。调查过程中且对象在证人等人员范围内才符合本条。 -/
theorem witnessQuestion_iff (f : WitnessQuestionFacts) :
    witnessQuestionRule.expected f = .established ↔
      f.inInvestigation = .established ∧
      f.withinWitnessOrOtherPersonnel = .established := by
  simp [witnessQuestionRule, mayQuestionWitness, FactStatus.all_eq_established_iff]

/-! ## 第23条：责令候查 -/

@[legal_source] def art23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 23, "1"⟩
  quotation := "被调查人涉嫌严重职务违法或者职务犯罪，并有下列情形之一的，经监察机关依法审批，可以对其采取责令候查措施： （一）不具有本法第二十四条第一款所列情形的； （二）符合留置条件，但患有严重疾病、生活不能自理的，系怀孕或者正在哺乳自己婴儿的妇女，或者生活不能自理的人的唯一扶养人； （三）案件尚未办结，但留置期限届满或者对被留置人员不需要继续采取留置措施的； （四）符合留置条件，但因为案件的特殊情况或者办理案件的需要，采取责令候查措施更为适宜的。"

@[legal_source] def art23p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 23, "2"⟩
  quotation := "被责令候查人员应当遵守以下规定： （一）未经监察机关批准不得离开所居住的直辖市、设区的市的城市市区或者不设区的市、县的辖区； （二）住址、工作单位和联系方式发生变动的，在二十四小时以内向监察机关报告； （三）在接到通知的时候及时到案接受调查； （四）不得以任何形式干扰证人作证； （五）不得串供或者伪造、隐匿、毁灭证据。"

@[legal_source] def art23p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 23, "3"⟩
  quotation := "被责令候查人员违反前款规定，情节严重的，可以依法予以留置。"

/-- 第23条第1款四类适用情形的事实输入。 -/
@[legal_model] structure OrderedWaitingFacts where
  investigatedPerson : FactStatus
  seriousDutyViolationOrCrime : FactStatus
  approved : FactStatus
  notWithinArt24Para1 : FactStatus
  meetsDetentionConditions : FactStatus
  seriousIllnessOrUnableSelfCare : FactStatus
  pregnantOrBreastfeeding : FactStatus
  soleCaregiver : FactStatus
  caseNotConcluded : FactStatus
  detentionTermExpired : FactStatus
  noLongerNeedsDetention : FactStatus
  specialCircumstancesOrNeed : FactStatus
  moreAppropriate : FactStatus

@[legal_auxiliary "第23条第1款四项适用情形的组合辅助，供主模型证明复用"]
def orderedWaitingGrounds (f : OrderedWaitingFacts) : FactStatus :=
  let healthOrCare :=
    f.seriousIllnessOrUnableSelfCare.or (f.pregnantOrBreastfeeding.or f.soleCaregiver)
  let g1 := f.notWithinArt24Para1
  let g2 := f.meetsDetentionConditions.and healthOrCare
  let g3 := f.caseNotConcluded.and (f.detentionTermExpired.or f.noLongerNeedsDetention)
  let g4 := f.meetsDetentionConditions.and (f.specialCircumstancesOrNeed.and f.moreAppropriate)
  g1.or (g2.or (g3.or g4))

@[legal_auxiliary "第23条第1款四项适用情形的命题展开，供主模型证明复用"]
private theorem orderedWaitingGrounds_iff (f : OrderedWaitingFacts) :
    orderedWaitingGrounds f = .established ↔
      f.notWithinArt24Para1 = .established ∨
      (f.meetsDetentionConditions = .established ∧
        (f.seriousIllnessOrUnableSelfCare = .established ∨
         f.pregnantOrBreastfeeding = .established ∨ f.soleCaregiver = .established)) ∨
      (f.caseNotConcluded = .established ∧
        (f.detentionTermExpired = .established ∨ f.noLongerNeedsDetention = .established)) ∨
      (f.meetsDetentionConditions = .established ∧
        f.specialCircumstancesOrNeed = .established ∧ f.moreAppropriate = .established) := by
  simp only [orderedWaitingGrounds, or_established, FactStatus.and_eq_established_iff]

@[legal_model] def orderedWaiting (f : OrderedWaitingFacts) : FactStatus :=
  FactStatus.all [f.investigatedPerson, f.seriousDutyViolationOrCrime, f.approved,
    orderedWaitingGrounds f]

@[legal_model] def orderedWaitingRule : LegalModel (OrderedWaitingFacts → FactStatus) :=
  ⟨{ source := art23p1, methods := [.literal]
     conclusion := "被调查人涉嫌严重职务违法或职务犯罪，具备四项情形之一并经依法审批，可以责令候查。第（二）项要求符合留置条件并具有列明健康、孕哺或唯一扶养情形；第（三）项要求案件尚未办结且留置期限届满或不需继续留置；第（四）项要求符合留置条件、特殊情形或办案需要且更适宜。"
     scopeNote := "仅核第1款是否具备采取责令候查的条件，不推断必须采取或实际执行；审批、健康、扶养及案件需要等开放事实由外部核定。"
     assumptions := ["四项情形按原文分别建模，任一成立且领导句条件齐备即可。"]
     externalFacts := ["被调查人身份、涉嫌严重职务违法或犯罪、审批、第24条第1款情形、符合留置条件、健康孕哺扶养事实、案件未办结、留置期限届满、不需继续留置、特殊情形或办案需要及更适宜判断。"] },
   orderedWaiting⟩

/-- 防误报；不作为缺陷入库；待法学复核。第23条第1款主体、涉嫌程度、审批与四项情形之一均须成立。 -/
theorem orderedWaiting_iff (f : OrderedWaitingFacts) :
    orderedWaitingRule.expected f = .established ↔
      f.investigatedPerson = .established ∧
      f.seriousDutyViolationOrCrime = .established ∧
      f.approved = .established ∧
      (f.notWithinArt24Para1 = .established ∨
        (f.meetsDetentionConditions = .established ∧
          (f.seriousIllnessOrUnableSelfCare = .established ∨
           f.pregnantOrBreastfeeding = .established ∨ f.soleCaregiver = .established)) ∨
        (f.caseNotConcluded = .established ∧
          (f.detentionTermExpired = .established ∨ f.noLongerNeedsDetention = .established)) ∨
        (f.meetsDetentionConditions = .established ∧
          f.specialCircumstancesOrNeed = .established ∧ f.moreAppropriate = .established)) := by
  simp [orderedWaitingRule, orderedWaiting, orderedWaitingGrounds_iff,
    FactStatus.all_eq_established_iff]

/-- 第23条第2款五项义务的事实输入。 -/
@[legal_model] structure WaitingObligationFacts where
  stayWithinJurisdictionOrApproved : FactStatus
  changeOccurred : FactStatus
  reportHours : Option Nat
  appearedOnNotice : FactStatus
  noWitnessInterference : FactStatus
  noCollusionOrEvidenceAlteration : FactStatus

/-- 第23条第2款第（二）项：发生变动后在二十四小时以内报告；未变动时不触发。 -/
@[legal_auxiliary "第23条第2款第（二）项二十四小时报告的组合辅助，供主模型证明复用"]
def reportWithin24 (changeOccurred : FactStatus) (hours : Option Nat) : FactStatus :=
  match changeOccurred with
  | .negated => .established
  | .established =>
      match hours with
      | some h => FactStatus.ofBool (decide (h ≤ 24))
      | none => .undetermined
  | .undetermined => .undetermined

@[legal_auxiliary "第23条第2款第（二）项二十四小时报告义务的展开，含未变动与缺证状态"]
private theorem reportWithin24_iff (c : FactStatus) (h : Option Nat) :
    reportWithin24 c h = .established ↔
      c = .negated ∨ (c = .established ∧ ∃ n, h = some n ∧ n ≤ 24) := by
  cases c <;> cases h with
  | none => simp [reportWithin24]
  | some n =>
      by_cases hn : n ≤ 24 <;> simp [reportWithin24, FactStatus.ofBool, hn]

@[legal_auxiliary "第23条第2款第（二）项报告义务三态展开，供主模型证明复用"]
private theorem reportWithin24_raw_three_state (c : FactStatus) (h : Option Nat) :
    (reportWithin24 c h = .established ↔
      c = .negated ∨ (c = .established ∧ ∃ n, h = some n ∧ n ≤ 24)) ∧
    (reportWithin24 c h = .negated ↔
      c = .established ∧ ∃ n, h = some n ∧ 24 < n) ∧
    (reportWithin24 c h = .undetermined ↔
      c = .undetermined ∨ (c = .established ∧ h = none)) := by
  cases c with
  | established =>
      cases h with
      | none => simp [reportWithin24]
      | some n =>
          by_cases hn : n ≤ 24
          · simp [reportWithin24, hn, FactStatus.ofBool]
          · have hgt : 24 < n := by omega
            simp [reportWithin24, hn, hgt, FactStatus.ofBool]
  | negated =>
      cases h <;> simp [reportWithin24]
  | undetermined =>
      cases h <;> simp [reportWithin24]

@[legal_model] def waitingObligations (f : WaitingObligationFacts) : FactStatus :=
  FactStatus.all [f.stayWithinJurisdictionOrApproved,
    reportWithin24 f.changeOccurred f.reportHours, f.appearedOnNotice,
    f.noWitnessInterference, f.noCollusionOrEvidenceAlteration]

@[legal_model] def waitingObligationsRule :
    LegalModel (WaitingObligationFacts → FactStatus) :=
  ⟨{ source := art23p2, methods := [.literal]
     conclusion := "五项义务并列：未经批准不离开限定辖区；住址、工作单位和联系方式变动后二十四小时以内报告；接通知及时到案；不以任何形式干扰证人作证；不串供或伪造、隐匿、毁灭证据。"
     scopeNote := "仅核义务履行事实，不推定违反后的责任或留置；离开辖区经批准属于第一项义务的例外；二十四小时报告含本数。"
     assumptions := ["变动报告用时以小时计，二十四小时含本数；未发生变动时不触发报告义务。"]
     externalFacts := ["是否离开辖区及批准、住址工作单位联系方式是否变动、报告时间、是否及时到案、是否干扰作证、是否串供或伪造隐匿毁灭证据。"] },
   waitingObligations⟩

/-- 第23条第2款第（二）项报告义务在主模型中固定其余四项义务成立时的完整三态充要
条件：变动成立后超过二十四小时报告（含任意小时数）一律否定；变动待定或变动成立但
报告用时缺失保留未定。 -/
theorem reportWithin24_three_state (f : WaitingObligationFacts) :
    let g : WaitingObligationFacts := { f with stayWithinJurisdictionOrApproved := .established, appearedOnNotice := .established, noWitnessInterference := .established, noCollusionOrEvidenceAlteration := .established }
    (waitingObligationsRule.expected g = .established ↔
      f.changeOccurred = .negated ∨ (f.changeOccurred = .established ∧ ∃ n, f.reportHours = some n ∧ n ≤ 24)) ∧
    (waitingObligationsRule.expected g = .negated ↔
      f.changeOccurred = .established ∧ ∃ n, f.reportHours = some n ∧ 24 < n) ∧
    (waitingObligationsRule.expected g = .undetermined ↔
      f.changeOccurred = .undetermined ∨ (f.changeOccurred = .established ∧ f.reportHours = none)) := by
  dsimp only
  have hg : waitingObligationsRule.expected
      { f with stayWithinJurisdictionOrApproved := .established, appearedOnNotice := .established, noWitnessInterference := .established, noCollusionOrEvidenceAlteration := .established } =
      reportWithin24 f.changeOccurred f.reportHours := by
    cases h : reportWithin24 f.changeOccurred f.reportHours <;>
      simp [waitingObligationsRule, waitingObligations, FactStatus.all,
        FactStatus.and, h]
  simpa [hg] using reportWithin24_raw_three_state f.changeOccurred f.reportHours

/-- 防误报；不作为缺陷入库；待法学复核。五项义务须全部满足；变动后报告二十四小时含本数，未变动时不触发报告义务。 -/
theorem waitingObligations_iff (f : WaitingObligationFacts) :
    waitingObligationsRule.expected f = .established ↔
      f.stayWithinJurisdictionOrApproved = .established ∧
      (f.changeOccurred = .negated ∨
        (f.changeOccurred = .established ∧
          ∃ h, f.reportHours = some h ∧ h ≤ 24)) ∧
      f.appearedOnNotice = .established ∧
      f.noWitnessInterference = .established ∧
      f.noCollusionOrEvidenceAlteration = .established := by
  simp [waitingObligationsRule, waitingObligations,
    FactStatus.all_eq_established_iff, reportWithin24_iff]

/-- 五项义务中任一项被明确违反即整体否定；报告义务对任意超过二十四小时的小时数均属
明确违反，不以第二十五小时为限。 -/
theorem waitingObligations_negated_iff (f : WaitingObligationFacts) :
    waitingObligationsRule.expected f = .negated ↔
      f.stayWithinJurisdictionOrApproved = .negated ∨
      (f.changeOccurred = .established ∧
        ∃ h, f.reportHours = some h ∧ 24 < h) ∨
      f.appearedOnNotice = .negated ∨
      f.noWitnessInterference = .negated ∨
      f.noCollusionOrEvidenceAlteration = .negated := by
  unfold waitingObligationsRule waitingObligations
  dsimp only
  rw [all_negated_iff]
  have hr : (FactStatus.negated =
        reportWithin24 f.changeOccurred f.reportHours) ↔
      (FactStatus.established = f.changeOccurred ∧
        ∃ h, f.reportHours = some h ∧ 24 < h) := by
    simpa [eq_comm] using
      (reportWithin24_raw_three_state f.changeOccurred f.reportHours).2.1
  simp [List.mem_cons, eq_comm, hr]

/-- 五项义务均未被否定且至少一项未定时，整体保留未定；明确违反与缺证因此严格区分。 -/
theorem waitingObligations_undetermined_iff (f : WaitingObligationFacts) :
    waitingObligationsRule.expected f = .undetermined ↔
      f.stayWithinJurisdictionOrApproved ≠ .negated ∧
      reportWithin24 f.changeOccurred f.reportHours ≠ .negated ∧
      f.appearedOnNotice ≠ .negated ∧
      f.noWitnessInterference ≠ .negated ∧
      f.noCollusionOrEvidenceAlteration ≠ .negated ∧
      (f.stayWithinJurisdictionOrApproved = .undetermined ∨
        reportWithin24 f.changeOccurred f.reportHours = .undetermined ∨
        f.appearedOnNotice = .undetermined ∨
        f.noWitnessInterference = .undetermined ∨
        f.noCollusionOrEvidenceAlteration = .undetermined) := by
  unfold waitingObligationsRule waitingObligations
  dsimp only
  rw [all_undetermined_iff]
  simp [List.mem_cons, eq_comm, and_assoc, and_left_comm, and_comm]

/-- 防误报；不作为缺陷入库；待法学复核。发生变动并已在二十四小时以内报告的，第（二）项满足；超过则否定。 -/
theorem reportWithin24_boundary :
    waitingObligationsRule.expected
        ⟨.established, .established, some 24, .established, .established, .established⟩ =
      .established ∧
    waitingObligationsRule.expected
        ⟨.established, .established, some 25, .established, .established, .established⟩ =
      .negated ∧
    waitingObligationsRule.expected
        ⟨.established, .established, some 26, .established, .established, .established⟩ =
      .negated ∧
    waitingObligationsRule.expected
        ⟨.established, .established, none, .established, .established, .established⟩ =
      .undetermined ∧
    waitingObligationsRule.expected
        ⟨.established, .negated, none, .established, .established, .established⟩ =
      .established := by
  decide

/-- 第23条第3款：违反前款且情节严重，并可依法留置；依法留置另需法定依据。 -/
@[legal_model] def detentionAfterWaitingBreach (f : WaitingObligationFacts)
    (serious lawfulDetentionBasis : FactStatus) : FactStatus :=
  (waitingObligations f).not.and (serious.and lawfulDetentionBasis)

@[legal_model] def detentionAfterWaitingBreachRule :
    LegalModel (WaitingObligationFacts → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art23p3, methods := [.literal]
     supporting := [⟨art23p2, .relatedProvision, "违反前款规定指第2款五项义务之一未履行。"⟩]
     conclusion := "被责令候查人员违反第2款义务且情节严重，可以依法予以留置；依法留置的实体与程序依据另由外部核定。"
     scopeNote := "仅核第3款触发条件，不把违反义务直接等同于留置自动成立，不判断情节严重标准。"
     externalFacts := ["第2款义务违反、情节严重及依法留置所需的法定依据。"] },
   detentionAfterWaitingBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。义务履行确定被否定、情节严重且具备依法留置依据时，第3款触发。 -/
theorem detentionAfterWaitingBreach_iff (f : WaitingObligationFacts)
    (serious lawfulBasis : FactStatus) :
    detentionAfterWaitingBreachRule.expected f serious lawfulBasis = .established ↔
      waitingObligations f = .negated ∧ serious = .established ∧
      lawfulBasis = .established := by
  simp [detentionAfterWaitingBreachRule, detentionAfterWaitingBreach,
    FactStatus.and_eq_established_iff, not_established_iff_negated]

/-- 第23条第3款触发入场的否定充要条件：义务全部履行，或情节严重/依法依据任一被否定。 -/
theorem detentionAfterWaitingBreach_negated_iff (f : WaitingObligationFacts)
    (serious lawfulBasis : FactStatus) :
    detentionAfterWaitingBreachRule.expected f serious lawfulBasis = .negated ↔
      waitingObligations f = .established ∨ serious = .negated ∨
      lawfulBasis = .negated := by
  unfold detentionAfterWaitingBreachRule detentionAfterWaitingBreach
  dsimp only
  cases hw : waitingObligations f <;>
    cases hs : serious <;> cases hb : lawfulBasis <;>
    simp [FactStatus.not, FactStatus.and]

/-- 第23条第3款触发入场保留未定的充要条件：无否定项且至少一项未定。 -/
theorem detentionAfterWaitingBreach_undetermined_iff (f : WaitingObligationFacts)
    (serious lawfulBasis : FactStatus) :
    detentionAfterWaitingBreachRule.expected f serious lawfulBasis = .undetermined ↔
      waitingObligations f ≠ .established ∧ serious ≠ .negated ∧
      lawfulBasis ≠ .negated ∧
      (waitingObligations f = .undetermined ∨ serious = .undetermined ∨
        lawfulBasis = .undetermined) := by
  unfold detentionAfterWaitingBreachRule detentionAfterWaitingBreach
  dsimp only
  cases hw : waitingObligations f <;>
    cases hs : serious <;> cases hb : lawfulBasis <;>
    simp [FactStatus.not, FactStatus.and]

/-- 从第23条第2款原始五项义务证明：任一项明确违反且情节严重并具备依法留置依据时，
第3款留置入口即成立；第二十六小时等任意超期报告属于明确违反，缺证才保留未定。 -/
theorem detentionAfterWaitingBreach_of_clearViolation (f : WaitingObligationFacts)
    (serious lawfulBasis : FactStatus)
    (hViolation :
      f.stayWithinJurisdictionOrApproved = .negated ∨
      (f.changeOccurred = .established ∧
        ∃ h, f.reportHours = some h ∧ 24 < h) ∨
      f.appearedOnNotice = .negated ∨
      f.noWitnessInterference = .negated ∨
      f.noCollusionOrEvidenceAlteration = .negated)
    (hSerious : serious = .established)
    (hBasis : lawfulBasis = .established) :
    detentionAfterWaitingBreachRule.expected f serious lawfulBasis = .established := by
  have hW : waitingObligations f = .negated := by
    simpa [waitingObligationsRule] using (waitingObligations_negated_iff f).mpr hViolation
  rw [detentionAfterWaitingBreach_iff]
  exact ⟨hW, hSerious, hBasis⟩

/-! ## 第24条：留置 -/

@[legal_source] def art24p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 24, "1"⟩
  quotation := "被调查人涉嫌贪污贿赂、失职渎职等严重职务违法或者职务犯罪，监察机关已经掌握其部分违法犯罪事实及证据，仍有重要问题需要进一步调查，并有下列情形之一的，经监察机关依法审批，可以将其留置在特定场所： （一）涉及案情重大、复杂的； （二）可能逃跑、自杀的； （三）可能串供或者伪造、隐匿、毁灭证据的； （四）可能有其他妨碍调查行为的。"

@[legal_source] def art24p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 24, "2"⟩
  quotation := "对涉嫌行贿犯罪或者共同职务犯罪的涉案人员，监察机关可以依照前款规定采取留置措施。"

@[legal_model] structure DetentionFacts where
  subjectIsInvestigatedPerson : FactStatus
  subjectIsBriberyOrJointCrimeInvolvedPerson : FactStatus
  seriousDutyViolationOrCrime : FactStatus
  partialFactsAndEvidence : FactStatus
  importantIssuesRemain : FactStatus
  majorOrComplex : FactStatus
  mayEscapeOrSuicide : FactStatus
  mayColludeOrAlterEvidence : FactStatus
  mayOtherObstruction : FactStatus
  approved : FactStatus

@[legal_model] def detentionSubjectWithinArt24 (f : DetentionFacts) : FactStatus :=
  f.subjectIsInvestigatedPerson.or f.subjectIsBriberyOrJointCrimeInvolvedPerson

@[legal_model] def detentionGround (f : DetentionFacts) : FactStatus :=
  f.majorOrComplex.or
    (f.mayEscapeOrSuicide.or
      (f.mayColludeOrAlterEvidence.or f.mayOtherObstruction))

@[legal_model] def mayDetain (f : DetentionFacts) : FactStatus :=
  FactStatus.all [detentionSubjectWithinArt24 f, f.seriousDutyViolationOrCrime,
    f.partialFactsAndEvidence, f.importantIssuesRemain, detentionGround f, f.approved]

@[legal_model] def detentionRule : LegalModel (DetentionFacts → FactStatus) :=
  ⟨{ source := art24p1, methods := [.literal, .systematic]
     supporting := [⟨art24p2, .relatedProvision, "同一条第二款：涉嫌行贿犯罪或共同职务犯罪的涉案人员依照第1款采取留置。"⟩]
     conclusion := "被调查人或第2款涉案人员涉嫌贪污贿赂、失职渎职等严重职务违法或职务犯罪，已掌握部分事实及证据，仍有重要问题需调查，并具有四类情形之一且经审批，可以留置。"
     scopeNote := "第2款涉案人员依照第1款条件，不另造一套条件；第3款场所设置管理监督依照国家有关规定，本模块不建模。"
     assumptions := ["四类情形任一成立即可；审批为独立要件。"]
     externalFacts := ["主体身份及涉嫌性质、已掌握部分事实证据、重要问题、四类情形、依法审批。"] },
   mayDetain⟩

/-- 防误报；不作为缺陷入库；待法学复核。第24条第1、2款主体与全部实体、程序和四类情形之一须成立。 -/
theorem mayDetain_iff (f : DetentionFacts) :
    detentionRule.expected f = .established ↔
      (f.subjectIsInvestigatedPerson = .established ∨
        f.subjectIsBriberyOrJointCrimeInvolvedPerson = .established) ∧
      f.seriousDutyViolationOrCrime = .established ∧
      f.partialFactsAndEvidence = .established ∧
      f.importantIssuesRemain = .established ∧
      (f.majorOrComplex = .established ∨ f.mayEscapeOrSuicide = .established ∨
        f.mayColludeOrAlterEvidence = .established ∨ f.mayOtherObstruction = .established) ∧
      f.approved = .established := by
  simp [detentionRule, mayDetain, detentionSubjectWithinArt24, detentionGround,
    FactStatus.all_eq_established_iff, or_established]

/-- 防误报；不作为缺陷入库；待法学复核。合成回归：涉案人员适用同款条件，缺任一情节或审批即不成立。 -/
theorem detention_examples :
    let base : DetentionFacts :=
      ⟨.negated, .established, .established, .established, .established,
       .negated, .negated, .negated, .established, .established⟩
    mayDetain base = .established ∧
    mayDetain { base with approved := .negated } = .negated ∧
    mayDetain { base with mayOtherObstruction := .negated } = .negated ∧
    mayDetain { base with subjectIsBriberyOrJointCrimeInvolvedPerson := .negated } =
      .negated ∧
    mayDetain { base with partialFactsAndEvidence := .undetermined } =
      .undetermined := by
  decide

/-! ## 第25条：管护 -/

@[legal_source] def art25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 25, "1"⟩
  quotation := "对于未被留置的下列人员，监察机关发现存在逃跑、自杀等重大安全风险的，经依法审批，可以进行管护： （一）涉嫌严重职务违法或者职务犯罪的自动投案人员； （二）在接受谈话、函询、询问过程中，交代涉嫌严重职务违法或者职务犯罪问题的人员； （三）在接受讯问过程中，主动交代涉嫌重大职务犯罪问题的人员。"

@[legal_source] def art25p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 25, "2"⟩
  quotation := "采取管护措施后，应当立即将被管护人员送留置场所，至迟不得超过二十四小时。"

@[legal_model] structure GuardingFacts where
  notDetained : FactStatus
  autoSurrender : FactStatus
  confessedInTalkInquiryQuestion : FactStatus
  voluntaryMajorCrimeInInterrogation : FactStatus
  majorSafetyRisk : FactStatus
  approved : FactStatus

@[legal_model] def guardingCategories (f : GuardingFacts) : FactStatus :=
  f.autoSurrender.or
    (f.confessedInTalkInquiryQuestion.or f.voluntaryMajorCrimeInInterrogation)

@[legal_model] def mayGuard (f : GuardingFacts) : FactStatus :=
  FactStatus.all [f.notDetained, guardingCategories f, f.majorSafetyRisk, f.approved]

@[legal_model] def guardingRule : LegalModel (GuardingFacts → FactStatus) :=
  ⟨{ source := art25p1, methods := [.literal]
     conclusion := "管护限于未被留置的三类人员之一，且发现存在逃跑、自杀等重大安全风险并经依法审批。"
     scopeNote := "仅核第25条第1款适用条件，不判断重大安全风险程度、审批程序细节或实际管护措施；管护决定期限及后续处断联核第46条第4款，通知、变更与折抵联核第50条。"
     assumptions := ["三类对象按原文分别建模，任一成立即可；未被留置为独立要件。"]
     externalFacts := ["是否被留置、三类人员身份、重大安全风险、依法审批。"] },
   mayGuard⟩

/-- 防误报；不作为缺陷入库；待法学复核。第25条第1款对象、未被留置、重大安全风险及审批须同时成立。 -/
theorem mayGuard_iff (f : GuardingFacts) :
    guardingRule.expected f = .established ↔
      f.notDetained = .established ∧
      (f.autoSurrender = .established ∨
        f.confessedInTalkInquiryQuestion = .established ∨
        f.voluntaryMajorCrimeInInterrogation = .established) ∧
      f.majorSafetyRisk = .established ∧ f.approved = .established := by
  simp [guardingRule, mayGuard, guardingCategories, FactStatus.all_eq_established_iff,
    or_established]

/-- 第25条第2款送留置场所的期限：仅核对小时数不超过24小时；立即性作为外部事实。 -/
@[legal_model] def transferWithin24 (hours : Nat) : FactStatus :=
  FactStatus.ofBool (decide (hours ≤ 24))

@[legal_model] def guardingTransferRule : LegalModel (Nat → FactStatus) :=
  ⟨{ source := art25p2, methods := [.literal]
     conclusion := "采取管护后应立即送留置场所，至迟不超过二十四小时；上界二十四小时含本数。"
     scopeNote := "仅核对送留置场所的二十四小时上界，不判断立即送送的合理用时、实际起算时点或留置身份转换。"
     assumptions := ["用时以自然小时计，二十四小时含本数；起算事件与到场所时点由外部核定。"]
     externalFacts := ["采取管护的时点及实际到达留置场所的时点。"] }, transferWithin24⟩

/-- 防误报；不作为缺陷入库；待法学复核。送留置场所二十四小时含本数，二十五小时越界。 -/
theorem guardTransfer_iff (hours : Nat) :
    guardingTransferRule.expected hours = .established ↔ hours ≤ 24 := by
  simp [guardingTransferRule, transferWithin24, ofBool_established]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：24小时允许，25小时越界。 -/
theorem guardTransfer_examples :
    guardingTransferRule.expected 0 = .established ∧
    guardingTransferRule.expected 24 = .established ∧
    guardingTransferRule.expected 25 = .negated := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。合成对照：三类对象分别成立；以自动投案类为
基准仅改未被留置或审批则否定，仅改重大安全风险为未定则保留未定；移送时限另由
`guardTransfer_examples` 独立核对。 -/
theorem guarding_examples :
    let base : GuardingFacts :=
      ⟨.established, .established, .negated, .negated, .established, .established⟩
    mayGuard base = .established ∧
    mayGuard ⟨.established, .negated, .established, .negated,
        .established, .established⟩ = .established ∧
    mayGuard ⟨.established, .negated, .negated, .established,
        .established, .established⟩ = .established ∧
    mayGuard { base with notDetained := .negated } = .negated ∧
    mayGuard { base with approved := .negated } = .negated ∧
    mayGuard { base with majorSafetyRisk := .undetermined } = .undetermined := by
  decide

/-! ## 第46条：管护审批与七日决定期限（与第25条联核） -/

@[legal_source] def art46p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 46, "1"⟩
  quotation := "采取强制到案、责令候查或者管护措施，应当按照规定的权限和程序，经监察机关主要负责人批准。"

@[legal_source] def art46p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 46, "2"⟩
  quotation := "强制到案持续的时间不得超过十二小时；需要采取管护或者留置措施的，强制到案持续的时间不得超过二十四小时。不得以连续强制到案的方式变相拘禁被调查人。"

@[legal_source] def art46p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 46, "3"⟩
  quotation := "责令候查最长不得超过十二个月。"

@[legal_source] def art46p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 46, "4"⟩
  quotation := "监察机关采取管护措施的，应当在七日以内依法作出留置或者解除管护的决定，特殊情况下可以延长一日至三日。"

@[legal_model] structure GuardingApprovalFacts where
  withinAuthorityAndProcedure : FactStatus
  approvedByMainResponsiblePerson : FactStatus

@[legal_model] def guardingApproved (f : GuardingApprovalFacts) : FactStatus :=
  FactStatus.all [f.withinAuthorityAndProcedure, f.approvedByMainResponsiblePerson]

@[legal_model] def guardingApprovalRule : LegalModel (GuardingApprovalFacts → FactStatus) :=
  ⟨{ source := art46p1, methods := [.literal]
     supporting := [⟨art25p1, .relatedProvision, "第25条设定管护适用条件；第46条第1款补充管护措施须按规定的权限和程序经监察机关主要负责人批准。"⟩]
     conclusion := "采取管护措施应当按照规定的权限和程序，经监察机关主要负责人批准。"
     scopeNote := "仅核第46条第1款中与管护相关的审批主体与权限程序要件，不判断批准文书形式、审批时限或强制到案、责令候查的其他规则。"
     assumptions := ["规定的权限和程序作为外部事实核定，不以本模块推定具体层级。"]
     externalFacts := ["规定的权限和程序、监察机关主要负责人批准事实。"] },
   guardingApproved⟩

/-- 防误报；不作为缺陷入库；待法学复核。管护审批须同时满足权限程序和主要负责人批准。 -/
theorem guardingApproval_iff (f : GuardingApprovalFacts) :
    guardingApprovalRule.expected f = .established ↔
      f.withinAuthorityAndProcedure = .established ∧
        f.approvedByMainResponsiblePerson = .established := by
  simp [guardingApprovalRule, guardingApproved, FactStatus.all_eq_established_iff]

/-- 第46条第4款：管护后七日以内作出留置或者解除管护的决定；特殊情况下延长一日至三日。
`daysSinceTakingGuardianship` 自采取管护之日起计算的完整日数；
`extensionDays` 仅在特殊情况成立时表示延长日数，须为一日至三日。 -/
@[legal_model] structure GuardingDecisionFacts where
  daysSinceTakingGuardianship : Nat
  decisionMade : FactStatus
  specialCircumstances : FactStatus
  extensionDays : Nat

/-- 决定期限：七日以内按期；超过十日绝对逾期。第八至第十日仅在特殊情况成立且
一至三日延长足以覆盖该日数时，按特殊情况的三值状态判断（成立按期、否定逾期、待定保留）；
延长日数不符合一日至三日或不足以覆盖该日数的，即使特殊情况待查也按逾期否定。 -/
@[legal_model] def withinGuardingDecisionPeriod (f : GuardingDecisionFacts) : FactStatus :=
  if f.daysSinceTakingGuardianship ≤ 7 then
    .established
  else if 10 < f.daysSinceTakingGuardianship then
    .negated
  else if 1 ≤ f.extensionDays ∧ f.extensionDays ≤ 3 ∧
      f.daysSinceTakingGuardianship ≤ 7 + f.extensionDays then
    f.specialCircumstances
  else
    .negated

private theorem withinGuardingDecisionPeriod_est (f : GuardingDecisionFacts) :
    withinGuardingDecisionPeriod f = .established ↔
      f.daysSinceTakingGuardianship ≤ 7 ∨
        (f.specialCircumstances = .established ∧
          1 ≤ f.extensionDays ∧ f.extensionDays ≤ 3 ∧
          f.daysSinceTakingGuardianship ≤ 7 + f.extensionDays) := by
  unfold withinGuardingDecisionPeriod
  by_cases h7 : f.daysSinceTakingGuardianship ≤ 7
  · simp [h7]
  · by_cases h10 : 10 < f.daysSinceTakingGuardianship
    · have hbad : ¬ (1 ≤ f.extensionDays ∧ f.extensionDays ≤ 3 ∧
           f.daysSinceTakingGuardianship ≤ 7 + f.extensionDays) := by
        rintro ⟨_, h3, h4⟩; omega
      simp [h7, h10, hbad]
    · by_cases hv : 1 ≤ f.extensionDays ∧ f.extensionDays ≤ 3 ∧
          f.daysSinceTakingGuardianship ≤ 7 + f.extensionDays
      · cases hs : f.specialCircumstances <;> simp [h7, h10, hv]
      · simp [h7, h10, hv]

private theorem withinGuardingDecisionPeriod_neg (f : GuardingDecisionFacts) :
    withinGuardingDecisionPeriod f = .negated ↔
      7 < f.daysSinceTakingGuardianship ∧
        (10 < f.daysSinceTakingGuardianship ∨
          f.specialCircumstances = .negated ∨
          ¬ (1 ≤ f.extensionDays ∧ f.extensionDays ≤ 3 ∧
              f.daysSinceTakingGuardianship ≤ 7 + f.extensionDays)) := by
  unfold withinGuardingDecisionPeriod
  by_cases h7 : f.daysSinceTakingGuardianship ≤ 7
  · have hnot : ¬ 7 < f.daysSinceTakingGuardianship := by omega
    simp [h7, hnot]
  · have hgt : 7 < f.daysSinceTakingGuardianship := by omega
    by_cases h10 : 10 < f.daysSinceTakingGuardianship
    · simp [h7, hgt, h10]
    · by_cases hv : 1 ≤ f.extensionDays ∧ f.extensionDays ≤ 3 ∧
          f.daysSinceTakingGuardianship ≤ 7 + f.extensionDays
      · cases hs : f.specialCircumstances <;> simp [h7, hgt, h10, hv]
      · simp [h7, hgt, h10, hv]

private theorem withinGuardingDecisionPeriod_undet (f : GuardingDecisionFacts) :
    withinGuardingDecisionPeriod f = .undetermined ↔
      7 < f.daysSinceTakingGuardianship ∧
        f.daysSinceTakingGuardianship ≤ 10 ∧
        f.specialCircumstances = .undetermined ∧
        1 ≤ f.extensionDays ∧ f.extensionDays ≤ 3 ∧
        f.daysSinceTakingGuardianship ≤ 7 + f.extensionDays := by
  unfold withinGuardingDecisionPeriod
  by_cases h7 : f.daysSinceTakingGuardianship ≤ 7
  · have hnot : ¬ 7 < f.daysSinceTakingGuardianship := by omega
    simp [h7, hnot]
  · have hgt : 7 < f.daysSinceTakingGuardianship := by omega
    by_cases h10 : 10 < f.daysSinceTakingGuardianship
    · have hnot : ¬ f.daysSinceTakingGuardianship ≤ 10 := by omega
      simp [h7, hgt, h10, hnot]
    · have hle : f.daysSinceTakingGuardianship ≤ 10 := by omega
      by_cases hv : 1 ≤ f.extensionDays ∧ f.extensionDays ≤ 3 ∧
          f.daysSinceTakingGuardianship ≤ 7 + f.extensionDays
      · cases hs : f.specialCircumstances <;> simp [h7, hgt, h10, hle, hv]
      · simp [h7, hgt, h10, hle, hv]

/-- 已作出决定时按是否落在允许期限内；尚未作出决定时，期内保留未定，逾期否定。 -/
@[legal_model] def guardingDecisionCompliance (f : GuardingDecisionFacts) : FactStatus :=
  match f.decisionMade with
  | .established => withinGuardingDecisionPeriod f
  | .negated =>
      match withinGuardingDecisionPeriod f with
      | .established => .undetermined
      | .negated => .negated
      | .undetermined => .undetermined
  | .undetermined => .undetermined

@[legal_model] def guardingDecisionRule :
    LegalModel (GuardingDecisionFacts → FactStatus) :=
  ⟨{ source := art46p4, methods := [.literal, .systematic]
     supporting := [
       ⟨art25p2, .relatedProvision, "第25条第2款仅规定送留置场所的二十四小时上限；作出留置或者解除管护决定的期限由第46条第4款补充。"⟩]
     conclusion := "监察机关采取管护措施的，应当在七日以内依法作出留置或者解除管护的决定，特殊情况下可以延长一日至三日；决定期限自采取管护之日起算。"
     scopeNote := "仅核第46条第4款的决定期限与一至三日延长条件，不判断决定内容本身是否合法；留置决定另受第24条条件约束，解除管护后的通知另见第50条。"
     assumptions := ["以采取管护之日起经过的完整日数计；七日含本数，特殊情况延长一日至三日时最迟十日。"]
     externalFacts := ["采取管护之日、是否已作出留置或者解除管护的决定、是否存在特殊情况及实际延长日数。"] },
   guardingDecisionCompliance⟩

/-- 防误报；不作为缺陷入库；待法学复核。决定按期成立恰好对应已作出决定且落在七日或经
一至三日延长后的期限内。 -/
theorem guardingDecision_iff (f : GuardingDecisionFacts) :
    guardingDecisionRule.expected f = .established ↔
      f.decisionMade = .established ∧
        (f.daysSinceTakingGuardianship ≤ 7 ∨
          (f.specialCircumstances = .established ∧ 1 ≤ f.extensionDays ∧
            f.extensionDays ≤ 3 ∧
            f.daysSinceTakingGuardianship ≤ 7 + f.extensionDays)) := by
  unfold guardingDecisionRule guardingDecisionCompliance
  dsimp only
  cases hd : f.decisionMade
  · simp [withinGuardingDecisionPeriod_est f]
  · cases hw : withinGuardingDecisionPeriod f <;> simp
  · simp

/-- 决定合规被否定恰好对应决定事实已明确（已决定或明确未决定）且期限状态为否定；
超过十日时无论特殊情况或延长日数如何均绝对逾期否定。 -/
theorem guardingDecision_negated_iff (f : GuardingDecisionFacts) :
    guardingDecisionRule.expected f = .negated ↔
      (f.decisionMade = .established ∨ f.decisionMade = .negated) ∧
        (7 < f.daysSinceTakingGuardianship ∧
          (10 < f.daysSinceTakingGuardianship ∨
            f.specialCircumstances = .negated ∨
            ¬ (1 ≤ f.extensionDays ∧ f.extensionDays ≤ 3 ∧
                f.daysSinceTakingGuardianship ≤ 7 + f.extensionDays))) := by
  have hc : guardingDecisionRule.expected f = .negated ↔
      (f.decisionMade = .established ∨ f.decisionMade = .negated) ∧
        withinGuardingDecisionPeriod f = .negated := by
    unfold guardingDecisionRule guardingDecisionCompliance
    dsimp only
    cases hd : f.decisionMade <;>
      cases hw : withinGuardingDecisionPeriod f <;> simp
  rw [hc, withinGuardingDecisionPeriod_neg f]

/-- 任意超过十日且决定事实明确（已作出或明确未作出）的记录，均属绝对超期并否定。 -/
theorem guardingDecision_absoluteOverdue_negated (f : GuardingDecisionFacts)
    (hDays : 10 < f.daysSinceTakingGuardianship)
    (hDecision : f.decisionMade = .established ∨ f.decisionMade = .negated) :
    guardingDecisionRule.expected f = .negated := by
  rw [guardingDecision_negated_iff]
  exact ⟨hDecision, by omega, Or.inl hDays⟩

/-- 决定合规保留未定恰好对应决定事实未定，或已决定/明确未决定与期限未定（含明确未决定但
仍在七日内）。 -/
theorem guardingDecision_undetermined_iff (f : GuardingDecisionFacts) :
    guardingDecisionRule.expected f = .undetermined ↔
      f.decisionMade = .undetermined ∨
        (f.decisionMade = .established ∧
          withinGuardingDecisionPeriod f = .undetermined) ∨
        (f.decisionMade = .negated ∧
          withinGuardingDecisionPeriod f = .established) ∨
        (f.decisionMade = .negated ∧
          withinGuardingDecisionPeriod f = .undetermined) := by
  unfold guardingDecisionRule guardingDecisionCompliance
  dsimp only
  cases hd : f.decisionMade
  · simp
  · cases hw : withinGuardingDecisionPeriod f <;> simp
  · simp

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：七日按期、八日逾期；特殊延长三日
至第十日按期、第十一日逾期；七日内即使延长日数不符合条件仍按期；未决定但仍在期限内
保留未定。 -/
theorem guardingDecision_examples :
    guardingDecisionRule.expected ⟨7, .established, .negated, 0⟩ = .established ∧
    guardingDecisionRule.expected ⟨8, .established, .negated, 0⟩ = .negated ∧
    guardingDecisionRule.expected ⟨10, .established, .established, 3⟩ = .established ∧
    guardingDecisionRule.expected ⟨11, .established, .established, 3⟩ = .negated ∧
    guardingDecisionRule.expected ⟨8, .established, .established, 1⟩ = .established ∧
    guardingDecisionRule.expected ⟨10, .established, .established, 4⟩ = .negated ∧
    guardingDecisionRule.expected ⟨3, .established, .established, 5⟩ = .established ∧
    guardingDecisionRule.expected ⟨5, .negated, .negated, 0⟩ = .undetermined ∧
    guardingDecisionRule.expected ⟨8, .negated, .negated, 0⟩ = .negated ∧
    guardingDecisionRule.expected ⟨8, .negated, .established, 2⟩ = .undetermined := by
  decide

/-! ## 第50条：管护、留置的通知、变更、保障与折抵（与第25条联核） -/

@[legal_source] def art50p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 50, "1"⟩
  quotation := "采取管护或者留置措施后，应当在二十四小时以内，通知被管护人员、被留置人员所在单位和家属，但有可能伪造、隐匿、毁灭证据，干扰证人作证或者串供等有碍调查情形的除外。有碍调查的情形消失后，应当立即通知被管护人员、被留置人员所在单位和家属。解除管护或者留置的，应当及时通知被管护人员、被留置人员所在单位和家属。"

@[legal_source] def art50p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 50, "2"⟩
  quotation := "被管护人员、被留置人员及其近亲属有权申请变更管护、留置措施。监察机关收到申请后，应当在三日以内作出决定；不同意变更措施的，应当告知申请人，并说明不同意的理由。"

@[legal_source] def art50p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 50, "3"⟩
  quotation := "监察机关应当保障被强制到案人员、被管护人员以及被留置人员的饮食、休息和安全，提供医疗服务。对其谈话、讯问的，应当合理安排时间和时长，谈话笔录、讯问笔录由被谈话人、被讯问人阅看后签名。"

@[legal_source] def art50p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 50, "4"⟩
  quotation := "被管护人员、被留置人员涉嫌犯罪移送司法机关后，被依法判处管制、拘役或者有期徒刑的，管护、留置一日折抵管制二日，折抵拘役、有期徒刑一日。"

@[legal_model] structure NotificationFacts where
  /-- 自采取管护或者留置措施起经过的小时数。 -/
  hoursSinceGuardOrDetention : Nat
  /-- 实际首次通知所在的小时数；none 表示截至此时尚未通知。 -/
  notifiedAtHours : Option Nat
  /-- 是否存在有碍调查情形。 -/
  obstructionExists : FactStatus
  /-- 有碍调查情形消失的小时数；none 表示尚未消失。 -/
  obstructionEndedAtHours : Option Nat
  /-- 有碍调查情形消失后是否立即通知。 -/
  notifiedImmediatelyAfterObstruction : FactStatus
  /-- 是否已解除管护或者留置。 -/
  releasedOrLifted : FactStatus
  /-- 解除后是否及时通知。 -/
  notifiedTimelyOnRelease : FactStatus

/-- 第50条第1款第一句：无障碍时须在实际通知时起二十四小时以内通知；有碍调查情形存在时
二十四小时义务暂不触发；障碍是否存在的判断本身待定时，仅实际二十四小时内通知可以确认履行。 -/
@[legal_model] def notifyWithin24 (f : NotificationFacts) : FactStatus :=
  match f.obstructionExists with
  | .negated =>
      match f.notifiedAtHours with
      | some h => FactStatus.ofBool (decide (h ≤ 24))
      | none => if f.hoursSinceGuardOrDetention ≤ 24 then .undetermined else .negated
  | .established => .established
  | .undetermined =>
      match f.notifiedAtHours with
      | some h => if h ≤ 24 then .established else .undetermined
      | none => .undetermined

/-- 第50条第1款第二句：有碍调查情形持续存在时属持续例外；情形消失后须实际立即通知；
未通知且已超过消失时点的按否定处理，消失时点尚未经过且未通知的保留未定。 -/
@[legal_model] def afterObstructionNotice (f : NotificationFacts) : FactStatus :=
  match f.obstructionExists with
  | .negated => .established
  | .undetermined => .undetermined
  | .established =>
      match f.obstructionEndedAtHours with
      | none => .established
      | some t =>
          match f.notifiedAtHours with
          | some h =>
              if t ≤ h then f.notifiedImmediatelyAfterObstruction
              else if f.hoursSinceGuardOrDetention ≤ t then .undetermined
              else .negated
          | none =>
              if f.hoursSinceGuardOrDetention ≤ t then .undetermined
              else .negated

/-- 第50条第1款第三句：解除管护或者留置后应当及时通知。 -/
@[legal_model] def releaseNotificationCompliance (f : NotificationFacts) : FactStatus :=
  match f.releasedOrLifted with
  | .negated => .established
  | .established => f.notifiedTimelyOnRelease
  | .undetermined => .undetermined

@[legal_model] def notificationCompliance (f : NotificationFacts) : FactStatus :=
  FactStatus.all [notifyWithin24 f, afterObstructionNotice f, releaseNotificationCompliance f]

@[legal_model] def notificationRule : LegalModel (NotificationFacts → FactStatus) :=
  ⟨{ source := art50p1, methods := [.literal]
     supporting := [⟨art25p1, .relatedProvision, "第50条第1款的通知义务适用于采取管护或者留置措施后的情形，与第25条管护衔接。"⟩]
     conclusion := "采取管护或者留置措施后，应当在二十四小时以内通知所在单位和家属；有碍调查情形存在时暂不触发并应在情形消失后立即通知；解除管护或者留置后应及时通知。"
     scopeNote := "仅核第50条第1款通知义务、实际通知事件、障碍消失事件及有碍调查例外，不判断有碍调查情形的实质认定或通知方式。"
     assumptions := ["二十四小时含本数；有碍调查情形成立且持续存在时二十四小时通知义务暂不触发，情形消失后以实际通知事件与立即性事实独立核对；解除后通知亦独立核对。"]
     externalFacts := ["采取管护或者留置措施的时点、经过小时数、实际首次通知时点、是否存在有碍调查情形及其消失时点、消失后是否立即通知、是否解除及解除后是否及时通知。"] },
   notificationCompliance⟩

/-- 第一项通知义务的三态充要条件：有碍调查情形存在时例外成立；无障碍或障碍未定时以
实际通知是否在二十四小时内及经过时间判断。 -/
theorem notifyWithin24_three_state (f : NotificationFacts) :
    (notifyWithin24 f = .established ↔
      f.obstructionExists = .established ∨
        ∃ h, f.notifiedAtHours = some h ∧ h ≤ 24) ∧
    (notifyWithin24 f = .negated ↔
      f.obstructionExists = .negated ∧
        ((∃ h, f.notifiedAtHours = some h ∧ 24 < h) ∨
          (f.notifiedAtHours = none ∧ 24 < f.hoursSinceGuardOrDetention))) ∧
    (notifyWithin24 f = .undetermined ↔
      (f.obstructionExists = .negated ∧ f.notifiedAtHours = none ∧
        f.hoursSinceGuardOrDetention ≤ 24) ∨
      (f.obstructionExists = .undetermined ∧
        ¬ ∃ h, f.notifiedAtHours = some h ∧ h ≤ 24)) := by
  unfold notifyWithin24
  cases hobs : f.obstructionExists
  · simp
  · cases hnot : f.notifiedAtHours with
    | none =>
        by_cases hnow : f.hoursSinceGuardOrDetention ≤ 24
        · simp [hnow]
        · have hgt : 24 < f.hoursSinceGuardOrDetention := by omega
          simp [hnow, hgt]
    | some h =>
        by_cases hh : h ≤ 24
        · simp [hh, FactStatus.ofBool]
        · have hgt : 24 < h := by omega
          simp [hh, hgt, FactStatus.ofBool]
  · cases hnot : f.notifiedAtHours with
    | none =>
        simp
    | some h =>
        by_cases hh : h ≤ 24
        · simp [hh]
        · simp [hh]

/-- 第二项障碍消失后通知义务的三态充要条件，区分持续例外、障碍消失与未通知。 -/
theorem afterObstructionNotice_three_state (f : NotificationFacts) :
    (afterObstructionNotice f = .established ↔
      f.obstructionExists = .negated ∨
        (f.obstructionExists = .established ∧
          (f.obstructionEndedAtHours = none ∨
            ∃ t h, f.obstructionEndedAtHours = some t ∧
              f.notifiedAtHours = some h ∧ t ≤ h ∧
              f.notifiedImmediatelyAfterObstruction = .established))) ∧
    (afterObstructionNotice f = .negated ↔
      f.obstructionExists = .established ∧
        ∃ t, f.obstructionEndedAtHours = some t ∧
          ((∃ h, f.notifiedAtHours = some h ∧ t ≤ h ∧
              f.notifiedImmediatelyAfterObstruction = .negated) ∨
            (t < f.hoursSinceGuardOrDetention ∧
              ∀ h, f.notifiedAtHours = some h → ¬ t ≤ h))) ∧
    (afterObstructionNotice f = .undetermined ↔
      f.obstructionExists = .undetermined ∨
        (f.obstructionExists = .established ∧
          ∃ t, f.obstructionEndedAtHours = some t ∧
            ((∃ h, f.notifiedAtHours = some h ∧ t ≤ h ∧
                f.notifiedImmediatelyAfterObstruction = .undetermined) ∨
              (f.hoursSinceGuardOrDetention ≤ t ∧
                ∀ h, f.notifiedAtHours = some h → ¬ t ≤ h)))) := by
  unfold afterObstructionNotice
  cases hobs : f.obstructionExists
  · -- established
    cases hend : f.obstructionEndedAtHours with
    | none =>
        simp
    | some t =>
        cases hnot : f.notifiedAtHours with
        | none =>
            by_cases hnow : f.hoursSinceGuardOrDetention ≤ t
            · simp [hnow]
            · have hgt : t < f.hoursSinceGuardOrDetention := by omega
              simp [hnow, hgt]
        | some h =>
            by_cases hth : t ≤ h
            · cases him : f.notifiedImmediatelyAfterObstruction <;>
                simp [hth]
            · by_cases hnow : f.hoursSinceGuardOrDetention ≤ t
              · have hlt : h < t := by omega
                simp [hth, hnow, hlt]
              · have hgt : t < f.hoursSinceGuardOrDetention := by omega
                have hlt : h < t := by omega
                simp [hth, hnow, hgt, hlt]
  · -- negated
    simp
  · -- undetermined
    simp

/-- 第三项解除后通知义务的三态充要条件。 -/
theorem releaseNotification_three_state (f : NotificationFacts) :
    (releaseNotificationCompliance f = .established ↔
      f.releasedOrLifted = .negated ∨
        (f.releasedOrLifted = .established ∧
          f.notifiedTimelyOnRelease = .established)) ∧
    (releaseNotificationCompliance f = .negated ↔
      f.releasedOrLifted = .established ∧
        f.notifiedTimelyOnRelease = .negated) ∧
    (releaseNotificationCompliance f = .undetermined ↔
      f.releasedOrLifted = .undetermined ∨
        (f.releasedOrLifted = .established ∧
          f.notifiedTimelyOnRelease = .undetermined)) := by
  unfold releaseNotificationCompliance
  cases hr : f.releasedOrLifted <;>
    cases ht : f.notifiedTimelyOnRelease <;> simp

/-- 防误报；不作为缺陷入库；待法学复核。通知合规成立须三项义务分别成立。 -/
theorem notification_iff (f : NotificationFacts) :
    notificationRule.expected f = .established ↔
      notifyWithin24 f = .established ∧
      afterObstructionNotice f = .established ∧
      releaseNotificationCompliance f = .established := by
  simp [notificationRule, notificationCompliance, FactStatus.all_eq_established_iff]

/-- 通知合规被否定恰好对应三项义务中任一项被否定。 -/
theorem notification_negated_iff (f : NotificationFacts) :
    notificationRule.expected f = .negated ↔
      notifyWithin24 f = .negated ∨
      afterObstructionNotice f = .negated ∨
      releaseNotificationCompliance f = .negated := by
  unfold notificationRule notificationCompliance
  dsimp only
  cases h1 : notifyWithin24 f <;>
    cases h2 : afterObstructionNotice f <;>
    cases h3 : releaseNotificationCompliance f <;>
    simp [FactStatus.all, FactStatus.and]

/-- 通知合规保留未定恰好对应三项均未被否定且至少一项未定。 -/
theorem notification_undetermined_iff (f : NotificationFacts) :
    notificationRule.expected f = .undetermined ↔
      notifyWithin24 f ≠ .negated ∧
      afterObstructionNotice f ≠ .negated ∧
      releaseNotificationCompliance f ≠ .negated ∧
      (notifyWithin24 f = .undetermined ∨
        afterObstructionNotice f = .undetermined ∨
        releaseNotificationCompliance f = .undetermined) := by
  unfold notificationRule notificationCompliance
  dsimp only
  cases h1 : notifyWithin24 f <;>
    cases h2 : afterObstructionNotice f <;>
    cases h3 : releaseNotificationCompliance f <;>
    simp [FactStatus.all, FactStatus.and]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：无障碍二十四小时首次通知通过、二十五
小时首次通知超期；期内待履行与逾期未履行区分；障碍持续属持续例外，障碍消失后未补通知
否定、立即通知通过；解除后通知独立核对。 -/
theorem notification_examples :
    notificationRule.expected
        ⟨24, some 24, .negated, none, .negated, .negated, .negated⟩ =
      .established ∧
    notificationRule.expected
        ⟨25, some 25, .negated, none, .negated, .negated, .negated⟩ =
      .negated ∧
    notificationRule.expected
        ⟨12, none, .negated, none, .negated, .negated, .negated⟩ =
      .undetermined ∧
    notificationRule.expected
        ⟨25, none, .negated, none, .negated, .negated, .negated⟩ =
      .negated ∧
    notificationRule.expected
        ⟨30, none, .established, none, .negated, .negated, .negated⟩ =
      .established ∧
    notificationRule.expected
        ⟨30, none, .established, some 26, .negated, .negated, .negated⟩ =
      .negated ∧
    notificationRule.expected
        ⟨21, some 20, .established, some 20, .established, .negated, .negated⟩ =
      .established ∧
    notificationRule.expected
        ⟨24, some 24, .negated, none, .negated, .established, .negated⟩ =
      .negated ∧
    notificationRule.expected
        ⟨24, some 24, .negated, none, .negated, .established, .established⟩ =
      .established := by
  decide

@[legal_model] structure ChangeApplicationFacts where
  daysToDecide : Nat
  agreedToChange : FactStatus
  reasonsExplained : FactStatus

@[legal_model] def changeDecisionCompliance (f : ChangeApplicationFacts) : FactStatus :=
  (if f.daysToDecide ≤ 3 then FactStatus.established else FactStatus.negated).and
    (f.agreedToChange.or f.reasonsExplained)

@[legal_model] def changeDecisionRule : LegalModel (ChangeApplicationFacts → FactStatus) :=
  ⟨{ source := art50p2, methods := [.literal]
     supporting := [⟨art25p1, .relatedProvision, "被管护人员及其近亲属的变更申请权与监察机关的决定义务，适用于第25条管护措施。"⟩]
     conclusion := "被管护人员、被留置人员及其近亲属有权申请变更管护、留置措施；监察机关收到申请后应当在三日以内作出决定；不同意变更的，应当告知申请人并说明理由。"
     scopeNote := "仅核第50条第2款的三日决定期限及不同意时的说明理由义务，不判断变更申请的实质审查标准。"
     assumptions := ["三日为自然日，含本数；同意变更时说明理由义务不触发。"]
     externalFacts := ["收到申请之日、作出决定所用日数、是否同意变更、不同意时是否告知并说明理由。"] },
   changeDecisionCompliance⟩

/-- 防误报；不作为缺陷入库；待法学复核。变更申请决定合规须三日内作出决定，且同意变更
或已告知并说明不同意理由。 -/
theorem changeDecision_iff (f : ChangeApplicationFacts) :
    changeDecisionRule.expected f = .established ↔
      f.daysToDecide ≤ 3 ∧
        (f.agreedToChange = .established ∨ f.reasonsExplained = .established) := by
  unfold changeDecisionRule changeDecisionCompliance
  dsimp only
  by_cases h : f.daysToDecide ≤ 3 <;>
    simp [h, FactStatus.and_eq_established_iff, or_established]

@[legal_model] structure CustodyCareFacts where
  careProvided : FactStatus
  interviewOccurred : FactStatus
  timeReasonablyArranged : FactStatus
  recordsReadAndSigned : FactStatus

@[legal_model] def custodyCareCompliance (f : CustodyCareFacts) : FactStatus :=
  FactStatus.all [f.careProvided,
    f.interviewOccurred.not.or
      (f.timeReasonablyArranged.and f.recordsReadAndSigned)]

@[legal_model] def custodyCareRule : LegalModel (CustodyCareFacts → FactStatus) :=
  ⟨{ source := art50p3, methods := [.literal]
     supporting := [⟨art25p1, .relatedProvision, "饮食、休息、安全与医疗服务保障及谈话讯问安排，适用于被管护人员。"⟩]
     conclusion := "监察机关应当保障被管护人员等的饮食、休息和安全并提供医疗服务；对其谈话、讯问的，应当合理安排时间和时长，笔录由被谈话人、被讯问人阅看后签名。"
     scopeNote := "仅核第50条第3款保障与笔录要件；谈话讯问未发生时，时间安排与签名要件不触发。"
     assumptions := ["谈话、讯问是否发生作为独立事实；笔录签名仅在该事实成立时核对。"]
     externalFacts := ["饮食休息安全与医疗服务保障、是否谈话或讯问、时间时长是否合理、笔录是否阅看后签名。"] },
   custodyCareCompliance⟩

/-- 防误报；不作为缺陷入库；待法学复核。保障义务成立且谈话讯问未发生或时间安排合理
并已阅看签名。 -/
theorem custodyCare_iff (f : CustodyCareFacts) :
    custodyCareRule.expected f = .established ↔
      f.careProvided = .established ∧
        (f.interviewOccurred = .negated ∨
          (f.timeReasonablyArranged = .established ∧
            f.recordsReadAndSigned = .established)) := by
  simp [custodyCareRule, custodyCareCompliance, FactStatus.all_eq_established_iff,
    FactStatus.and_eq_established_iff, or_established, not_established_iff_negated]

/-- 折抵刑期对应的刑种；纯换算分类，不单独构成法定规则。 -/
@[legal_auxiliary "折抵刑期对应的刑种分类，供折抵比例换算复用"]
inductive CustodySentence where
  | control
  | detention
  | fixedTerm
  deriving DecidableEq, Repr, Inhabited

@[legal_model] structure CreditFacts where
  transferredForCrime : FactStatus
  sentencedToPunishment : FactStatus
  sentence : CustodySentence
  guardingOrDetentionDays : Nat
  /-- 实际折抵日数，且仅计本次管护、留置（不含其他羁押来源）。 -/
  creditedDays : Nat
  /-- 已折抵日数是否确已排除其他羁押来源。 -/
  otherCustodySourcesExcluded : FactStatus
  /-- 所判刑期是否足够长以容纳全部折抵。 -/
  sentenceLongEnough : FactStatus

/-- 第50条第4款折抵比例：管制一日折抵二日，拘役或有期徒刑一日折抵一日；仅在移送司法
机关、被依法判刑、排除其他羁押来源且刑期足够长时核对，须与实际折抵日数精确相等（少折
与多折均不通过）；未触发时视为合规，前置事实缺证时保留未定。 -/
@[legal_model] def creditCompliance (f : CreditFacts) : FactStatus :=
  if f.transferredForCrime = .negated ∨ f.sentencedToPunishment = .negated then
    .established
  else if f.transferredForCrime = .undetermined ∨
      f.sentencedToPunishment = .undetermined then
    .undetermined
  else if f.otherCustodySourcesExcluded = .established ∧
      f.sentenceLongEnough = .established then
    match f.sentence with
    | .control =>
        FactStatus.ofBool (decide (f.creditedDays = 2 * f.guardingOrDetentionDays))
    | .detention =>
        FactStatus.ofBool (decide (f.creditedDays = f.guardingOrDetentionDays))
    | .fixedTerm =>
        FactStatus.ofBool (decide (f.creditedDays = f.guardingOrDetentionDays))
  else
    .undetermined

@[legal_model] def creditRule : LegalModel (CreditFacts → FactStatus) :=
  ⟨{ source := art50p4, methods := [.literal]
     supporting := [⟨art25p1, .relatedProvision, "管护、留置折抵刑期的规则适用于被管护人员。"⟩]
     conclusion := "被管护人员、被留置人员涉嫌犯罪移送司法机关后，被依法判处管制、拘役或者有期徒刑的，管护、留置一日折抵管制二日，折抵拘役、有期徒刑一日；只计本次管护、留置并排除其他羁押来源，刑期须足够长，折抵日数须与法定比例精确一致。"
     scopeNote := "仅核第50条第4款折抵比例与实际折抵日数精确一致，不判断刑期计算程序、余刑上限或裁判结果；多折与少折均不能作为合规通过。"
     assumptions := ["折抵仅在移送司法机关并被依法判处管制、拘役或者有期徒刑时触发；仅计本次管护、留置日数，其他羁押来源已排除且所判刑期足够长时核对精确倍数；前置事实缺证或存在其他羁押来源未排除时保留未定。"]
     externalFacts := ["是否移送司法机关、是否被依法判处管制拘役或有期徒刑、管护或留置日数、实际折抵日数、其他羁押来源是否排除及刑期是否足够长。"] },
   creditCompliance⟩

/-- 防误报；不作为缺陷入库；待法学复核。折抵合规成立恰好对应未触发（未移送或未判刑），
或已触发并排除其他羁押来源、刑期足够长且实际折抵日数精确等于法定倍数。 -/
theorem credit_iff (f : CreditFacts) :
    creditRule.expected f = .established ↔
      f.transferredForCrime = .negated ∨
      f.sentencedToPunishment = .negated ∨
        (f.transferredForCrime = .established ∧
          f.sentencedToPunishment = .established ∧
          f.otherCustodySourcesExcluded = .established ∧
          f.sentenceLongEnough = .established ∧
          (match f.sentence with
           | .control => f.creditedDays = 2 * f.guardingOrDetentionDays
           | .detention => f.creditedDays = f.guardingOrDetentionDays
           | .fixedTerm => f.creditedDays = f.guardingOrDetentionDays)) := by
  unfold creditRule creditCompliance
  dsimp only
  cases hsent : f.sentence
  · by_cases hEq : f.creditedDays = 2 * f.guardingOrDetentionDays
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
  · by_cases hEq : f.creditedDays = f.guardingOrDetentionDays
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
  · by_cases hEq : f.creditedDays = f.guardingOrDetentionDays
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]

/-- 折抵合规被否定恰好对应已触发且排除其他羁押来源、刑期足够长，但实际折抵日数与
法定精确倍数不符（少折或多折均否定）。 -/
theorem credit_negated_iff (f : CreditFacts) :
    creditRule.expected f = .negated ↔
      f.transferredForCrime = .established ∧
      f.sentencedToPunishment = .established ∧
      f.otherCustodySourcesExcluded = .established ∧
      f.sentenceLongEnough = .established ∧
        (match f.sentence with
         | .control => f.creditedDays ≠ 2 * f.guardingOrDetentionDays
         | .detention => f.creditedDays ≠ f.guardingOrDetentionDays
         | .fixedTerm => f.creditedDays ≠ f.guardingOrDetentionDays) := by
  unfold creditRule creditCompliance
  dsimp only
  cases hsent : f.sentence
  · by_cases hEq : f.creditedDays = 2 * f.guardingOrDetentionDays
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
  · by_cases hEq : f.creditedDays = f.guardingOrDetentionDays
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
  · by_cases hEq : f.creditedDays = f.guardingOrDetentionDays
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]

/-- 折抵合规保留未定恰好对应触发事实缺证，或已触发但其他羁押来源是否排除、刑期是否
足够长未获确认。 -/
theorem credit_undetermined_iff (f : CreditFacts) :
    creditRule.expected f = .undetermined ↔
      (f.transferredForCrime ≠ .negated ∧
        f.sentencedToPunishment ≠ .negated ∧
          (f.transferredForCrime ≠ .established ∨
            f.sentencedToPunishment ≠ .established)) ∨
      (f.transferredForCrime = .established ∧
        f.sentencedToPunishment = .established ∧
          (f.otherCustodySourcesExcluded ≠ .established ∨
            f.sentenceLongEnough ≠ .established)) := by
  unfold creditRule creditCompliance
  dsimp only
  cases hsent : f.sentence
  · by_cases hEq : f.creditedDays = 2 * f.guardingOrDetentionDays
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
  · by_cases hEq : f.creditedDays = f.guardingOrDetentionDays
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
  · by_cases hEq : f.creditedDays = f.guardingOrDetentionDays
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]
    · cases ht : f.transferredForCrime <;> cases hs : f.sentencedToPunishment <;>
        cases ho : f.otherCustodySourcesExcluded <;> cases hl : f.sentenceLongEnough <;>
        simp [hEq, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：三刑种均按精确倍数核对，多折与少折
同属否定；其他羁押来源未排除或刑期不足保留未定；未移送或未判刑时不触发。 -/
theorem credit_examples :
    creditRule.expected
        ⟨.established, .established, .control, 5, 10, .established, .established⟩ =
      .established ∧
    creditRule.expected
        ⟨.established, .established, .control, 5, 9, .established, .established⟩ =
      .negated ∧
    creditRule.expected
        ⟨.established, .established, .control, 5, 11, .established, .established⟩ =
      .negated ∧
    creditRule.expected
        ⟨.established, .established, .detention, 5, 5, .established, .established⟩ =
      .established ∧
    creditRule.expected
        ⟨.established, .established, .detention, 5, 4, .established, .established⟩ =
      .negated ∧
    creditRule.expected
        ⟨.established, .established, .detention, 5, 6, .established, .established⟩ =
      .negated ∧
    creditRule.expected
        ⟨.established, .established, .fixedTerm, 5, 5, .established, .established⟩ =
      .established ∧
    creditRule.expected
        ⟨.established, .established, .fixedTerm, 5, 4, .established, .established⟩ =
      .negated ∧
    creditRule.expected
        ⟨.established, .established, .fixedTerm, 5, 10, .established, .established⟩ =
      .negated ∧
    creditRule.expected
        ⟨.established, .established, .fixedTerm, 5, 5, .negated, .established⟩ =
      .undetermined ∧
    creditRule.expected
        ⟨.established, .established, .fixedTerm, 5, 5, .established, .negated⟩ =
      .undetermined ∧
    creditRule.expected
        ⟨.negated, .established, .fixedTerm, 5, 0, .negated, .negated⟩ =
      .established ∧
    creditRule.expected
        ⟨.established, .negated, .fixedTerm, 5, 0, .negated, .negated⟩ =
      .established ∧
    creditRule.expected
        ⟨.undetermined, .established, .fixedTerm, 5, 0, .negated, .negated⟩ =
      .undetermined := by
  decide

/-! ## 第26条：查询、冻结与解除退还 -/

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 26, "1"⟩
  quotation := "监察机关调查涉嫌贪污贿赂、失职渎职等严重职务违法或者职务犯罪，根据工作需要，可以依照规定查询、冻结涉案单位和个人的存款、汇款、债券、股票、基金份额等财产。有关单位和个人应当配合。"

@[legal_source] def art26p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 26, "2"⟩
  quotation := "冻结的财产经查明与案件无关的，应当在查明后三日内解除冻结，予以退还。"

@[legal_model] structure FreezeFacts where
  seriousDutyViolationOrCrimeInvestigation : FactStatus
  accordingToRules : FactStatus
  neededForWork : FactStatus
  involvedUnitsOrIndividuals : FactStatus
  listedPropertyTypes : FactStatus

@[legal_model] def mayQueryOrFreeze (f : FreezeFacts) : FactStatus :=
  FactStatus.all [f.seriousDutyViolationOrCrimeInvestigation, f.accordingToRules,
    f.neededForWork, f.involvedUnitsOrIndividuals, f.listedPropertyTypes]

@[legal_model] def queryFreezeRule : LegalModel (FreezeFacts → FactStatus) :=
  ⟨{ source := art26p1, methods := [.literal]
     conclusion := "调查严重职务违法或职务犯罪，根据工作需要并依照规定，可查询、冻结涉案单位和个人的存款、汇款、债券、股票、基金份额等财产；有关单位和个人应当配合。"
     scopeNote := "仅核第26条第1款措施条件，不判断配合义务违反后果、涉案财产范围或冻结实际执行；等财产与依照规定由外部事实核定。"
     assumptions := ["存款、汇款、债券、股票、基金份额等均归入列举财产类型事实。"]
     externalFacts := ["调查案件性质、规定依据、工作需要、涉案单位和个人及财产类型。"] },
   mayQueryOrFreeze⟩

/-- 防误报；不作为缺陷入库；待法学复核。第26条第1款五项事实须同时成立才符合建模条件。 -/
theorem mayQueryOrFreeze_iff (f : FreezeFacts) :
    queryFreezeRule.expected f = .established ↔
      f.seriousDutyViolationOrCrimeInvestigation = .established ∧
      f.accordingToRules = .established ∧ f.neededForWork = .established ∧
      f.involvedUnitsOrIndividuals = .established ∧ f.listedPropertyTypes = .established := by
  simp [queryFreezeRule, mayQueryOrFreeze, FactStatus.all_eq_established_iff]

/-- 第26条第2款：查明无关后三日内解除冻结并退还；三日含本数。 -/
@[legal_model] def freezeReleaseWithin (unrelated : FactStatus) (days : Nat) : FactStatus :=
  unrelated.and (FactStatus.ofBool (decide (days ≤ 3)))

@[legal_model] def freezeReleaseRule : LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := art26p2, methods := [.literal]
     conclusion := "冻结财产经查明与案件无关的，应当在查明后三日内解除冻结并退还；三日含本数。"
     scopeNote := "仅核查明无关后的解除退还期限，不判断查明程序、是否已退还或与案件无关状态之外的其他处理。"
     assumptions := ["以查明后经过的自然日计，三日含本数。"]
     externalFacts := ["是否经查明与案件无关及查明后实际解除退还所用日数。"] }, freezeReleaseWithin⟩

/-- 防误报；不作为缺陷入库；待法学复核。查明无关成立且所用日数不超过三日才符合解除退还期限。 -/
theorem freezeRelease_iff (unrelated : FactStatus) (days : Nat) :
    freezeReleaseRule.expected unrelated days = .established ↔
      unrelated = .established ∧ days ≤ 3 := by
  simp [freezeReleaseRule, freezeReleaseWithin, FactStatus.and_eq_established_iff,
    ofBool_established]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：查明无关后第3日允许、第4日越界，未查明无关或未定保持否定或待定。 -/
theorem freezeRelease_examples :
    freezeReleaseRule.expected .established 0 = .established ∧
    freezeReleaseRule.expected .established 3 = .established ∧
    freezeReleaseRule.expected .established 4 = .negated ∧
    freezeReleaseRule.expected .negated 3 = .negated ∧
    freezeReleaseRule.expected .undetermined 3 = .undetermined := by
  decide

/-! ## 第27条：搜查 -/

@[legal_source] def art27p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 27, "1"⟩
  quotation := "监察机关可以对涉嫌职务犯罪的被调查人以及可能隐藏被调查人或者犯罪证据的人的身体、物品、住处和其他有关地方进行搜查。在搜查时，应当出示搜查证，并有被搜查人或者其家属等见证人在场。"

@[legal_source] def art27p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 27, "2"⟩
  quotation := "搜查女性身体，应当由女性工作人员进行。"

@[legal_model] structure SearchFacts where
  dutyCrimeOrEvidenceHidingPerson : FactStatus
  withinBodyItemsResidenceOrRelatedPlace : FactStatus
  warrantShown : FactStatus
  witnessPresent : FactStatus
  femaleBody : FactStatus
  femaleStaffConducted : FactStatus

@[legal_model] def searchLawful (f : SearchFacts) : FactStatus :=
  FactStatus.all [f.dutyCrimeOrEvidenceHidingPerson,
    f.withinBodyItemsResidenceOrRelatedPlace, f.warrantShown, f.witnessPresent,
    f.femaleBody.not.or f.femaleStaffConducted]

@[legal_model] def searchRule : LegalModel (SearchFacts → FactStatus) :=
  ⟨{ source := art27p1, methods := [.literal]
     supporting := [⟨art27p2, .relatedProvision, "同一条第二款：搜查女性身体应由女性工作人员进行。"⟩]
     conclusion := "搜查对象为涉嫌职务犯罪的被调查人及可能隐藏被调查人或犯罪证据的人的身体、物品、住处和其他有关地方；须出示搜查证并有被搜查人或其家属等见证人在场；搜查女性身体须由女性工作人员进行。"
     scopeNote := "仅核第27条第1、2款条件与程序，不判断第3款提请公安机关配合的裁量及执行细节。"
     assumptions := ["女性身体搜查仅在女性身体事实成立时触发女性工作人员要件。"]
     externalFacts := ["对象身份、搜查范围、搜查证、见证人、是否搜查女性身体及执行人员身份。"] },
   searchLawful⟩

/-- 防误报；不作为缺陷入库；待法学复核。搜查各项条件及女性身体特别要求须恰当满足。 -/
theorem searchLawful_iff (f : SearchFacts) :
    searchRule.expected f = .established ↔
      f.dutyCrimeOrEvidenceHidingPerson = .established ∧
      f.withinBodyItemsResidenceOrRelatedPlace = .established ∧
      f.warrantShown = .established ∧ f.witnessPresent = .established ∧
      (f.femaleBody = .negated ∨ f.femaleStaffConducted = .established) := by
  simp [searchRule, searchLawful, FactStatus.all_eq_established_iff,
    or_established, not_established_iff_negated]

/-! ## 第28条：调取、查封、扣押与解除退还 -/

@[legal_source] def art28p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 28, "1"⟩
  quotation := "监察机关在调查过程中，可以调取、查封、扣押用以证明被调查人涉嫌违法犯罪的财物、文件和电子数据等信息。采取调取、查封、扣押措施，应当收集原物原件，会同持有人或者保管人、见证人，当面逐一拍照、登记、编号，开列清单，由在场人员当场核对、签名，并将清单副本交财物、文件的持有人或者保管人。"

@[legal_source] def art28p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 28, "2"⟩
  quotation := "对调取、查封、扣押的财物、文件，监察机关应当设立专用账户、专门场所，确定专门人员妥善保管，严格履行交接、调取手续，定期对账核实，不得毁损或者用于其他目的。对价值不明物品应当及时鉴定，专门封存保管。"

@[legal_source] def art28p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 28, "3"⟩
  quotation := "查封、扣押的财物、文件经查明与案件无关的，应当在查明后三日内解除查封、扣押，予以退还。"

@[legal_model] structure SeizureFacts where
  inInvestigation : FactStatus
  usedToProveDutyViolationOrCrime : FactStatus
  listedItems : FactStatus

@[legal_model] def maySeizeOrCollect (f : SeizureFacts) : FactStatus :=
  FactStatus.all [f.inInvestigation, f.usedToProveDutyViolationOrCrime, f.listedItems]

@[legal_model] def seizureRule : LegalModel (SeizureFacts → FactStatus) :=
  ⟨{ source := art28p1, methods := [.literal]
     conclusion := "调查过程中，可以调取、查封、扣押用以证明被调查人涉嫌违法犯罪的财物、文件和电子数据等信息。"
     scopeNote := "仅核第28条第1款前句措施条件，不判断具体程序履行、保管或价值不明物品处理。"
     externalFacts := ["调查过程中、证明用途、对象属于列明财物文件电子数据等。"] },
   maySeizeOrCollect⟩

/-- 防误报；不作为缺陷入库；待法学复核。调查过程中、证明用途与列明对象三项均成立才符合建模条件。 -/
theorem maySeizeOrCollect_iff (f : SeizureFacts) :
    seizureRule.expected f = .established ↔
      f.inInvestigation = .established ∧
      f.usedToProveDutyViolationOrCrime = .established ∧
      f.listedItems = .established := by
  simp [seizureRule, maySeizeOrCollect, FactStatus.all_eq_established_iff]

@[legal_model] structure SeizureProcedureFacts where
  originalsCollected : FactStatus
  joinedHolderCustodianWitness : FactStatus
  photographedEachItem : FactStatus
  registered : FactStatus
  numbered : FactStatus
  inventoryListed : FactStatus
  inventorySignedByPresent : FactStatus
  copyDelivered : FactStatus
  designatedCustody : FactStatus
  handoverAndReconciliation : FactStatus
  noDamageOrOtherUse : FactStatus
  /-- 物品价值是否不明；仅在价值不明时触发鉴定与专门封存义务。 -/
  valueUnknown : FactStatus
  unknownValueAppraisedAndSealed : FactStatus

@[legal_model] def seizureProcedure (f : SeizureProcedureFacts) : FactStatus :=
  FactStatus.all [f.originalsCollected, f.joinedHolderCustodianWitness,
    f.photographedEachItem, f.registered, f.numbered, f.inventoryListed,
    f.inventorySignedByPresent, f.copyDelivered, f.designatedCustody,
    f.handoverAndReconciliation, f.noDamageOrOtherUse,
    f.valueUnknown.not.or f.unknownValueAppraisedAndSealed]

@[legal_model] def seizureProcedureRule :
    LegalModel (SeizureProcedureFacts → FactStatus) :=
  ⟨{ source := art28p1, methods := [.literal, .systematic]
     supporting := [⟨art28p2, .relatedProvision, "同一条第二款：专项保管、交接对账、禁止毁损他用及价值不明物品鉴定封存。"⟩]
     conclusion := "调取查封扣押应收集原物原件，会同持有人或者保管人、见证人，当面逐一拍照、登记、编号，开列清单，由在场人员当场核对、签名并交副本；应专用保管、严格履行交接调取手续、定期对账、不得毁损或他用；价值不明物品应及时鉴定并专门封存。"
     scopeNote := "仅核第28条第1款后句及第2款程序要件，不判断清单形式细节、鉴定结论或违反程序的责任。"
     assumptions := ["会同、逐件拍照、登记、编号、开列清单、当场核对签名、副本交付、专用保管、交接对账、禁止毁损他用分别为独立要件，漏任一项不能通过；价值不明物品鉴定封存仅在价值不明事实成立时触发，价值明确时该项免鉴定。" ]
     externalFacts := ["原物原件、会同持有人保管人见证人、当面逐一拍照、登记、编号、开列清单及核对签名、副本交付、专用保管、交接调取与对账、禁止毁损他用、物品价值是否不明及需要时的鉴定封存。"] },
   seizureProcedure⟩

/-- 防误报；不作为缺陷入库；待法学复核。第28条第1款后句与第2款各项程序事实均须成立；
价值不明时的鉴定封存仅在价值不明成立时触发，价值明确时免鉴定。 -/
theorem seizureProcedure_iff (f : SeizureProcedureFacts) :
    seizureProcedureRule.expected f = .established ↔
      f.originalsCollected = .established ∧
      f.joinedHolderCustodianWitness = .established ∧
      f.photographedEachItem = .established ∧ f.registered = .established ∧
      f.numbered = .established ∧ f.inventoryListed = .established ∧
      f.inventorySignedByPresent = .established ∧ f.copyDelivered = .established ∧
      f.designatedCustody = .established ∧
      f.handoverAndReconciliation = .established ∧
      f.noDamageOrOtherUse = .established ∧
      (f.valueUnknown = .negated ∨
        f.unknownValueAppraisedAndSealed = .established) := by
  simp [seizureProcedureRule, seizureProcedure, FactStatus.all_eq_established_iff,
    or_established, not_established_iff_negated]

/-- 任一程序要件被否定即整体否定；价值不明而未鉴定封存亦属否定；价值明确时鉴定要件不触发。 -/
theorem seizureProcedure_negated_iff (f : SeizureProcedureFacts) :
    seizureProcedureRule.expected f = .negated ↔
      f.originalsCollected = .negated ∨
      f.joinedHolderCustodianWitness = .negated ∨
      f.photographedEachItem = .negated ∨ f.registered = .negated ∨
      f.numbered = .negated ∨ f.inventoryListed = .negated ∨
      f.inventorySignedByPresent = .negated ∨ f.copyDelivered = .negated ∨
      f.designatedCustody = .negated ∨
      f.handoverAndReconciliation = .negated ∨
      f.noDamageOrOtherUse = .negated ∨
      (f.valueUnknown = .established ∧
        f.unknownValueAppraisedAndSealed = .negated) := by
  unfold seizureProcedureRule seizureProcedure
  dsimp only
  rw [all_negated_iff]
  have hVal :
      (FactStatus.negated =
          f.valueUnknown.not.or f.unknownValueAppraisedAndSealed) ↔
        (FactStatus.established = f.valueUnknown ∧
          FactStatus.negated = f.unknownValueAppraisedAndSealed) := by
    cases f.valueUnknown <;> cases f.unknownValueAppraisedAndSealed <;>
      simp [FactStatus.not, FactStatus.or]
  simp [List.mem_cons, eq_comm, hVal]

/-- 防误报；不作为缺陷入库；待法学复核。合成对照：价值明确且未鉴定仍合规；价值不明
而未鉴定封存则不合规；仅漏逐件拍照即否定；要件缺证保留未定。 -/
theorem seizureProcedure_examples :
    let base : SeizureProcedureFacts :=
      ⟨.established, .established, .established, .established, .established,
        .established, .established, .established, .established, .established,
        .established, .negated, .negated⟩
    seizureProcedureRule.expected base = .established ∧
    seizureProcedureRule.expected
        { base with valueUnknown := .established, unknownValueAppraisedAndSealed := .negated } =
      .negated ∧
    seizureProcedureRule.expected
        { base with photographedEachItem := .negated } = .negated ∧
    seizureProcedureRule.expected
        { base with joinedHolderCustodianWitness := .undetermined } =
      .undetermined := by
  decide

/-- 第28条第3款：查明无关后三日内解除查封扣押并退还。 -/
@[legal_model] def seizureReleaseWithin (unrelated : FactStatus) (days : Nat) : FactStatus :=
  unrelated.and (FactStatus.ofBool (decide (days ≤ 3)))

@[legal_model] def seizureReleaseRule : LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := art28p3, methods := [.literal]
     conclusion := "查封、扣押的财物文件经查明与案件无关的，应当在查明后三日内解除查封、扣押并退还；三日含本数。"
     scopeNote := "仅核查明无关后的解除退还期限，不判断查明程序、退还方式或财物毁损责任。"
     assumptions := ["以查明后经过的自然日计，三日含本数。"]
     externalFacts := ["是否经查明与案件无关及查明后解除退还所用日数。"] }, seizureReleaseWithin⟩

/-- 防误报；不作为缺陷入库；待法学复核。查明无关成立且所用日数不超过三日才符合解除退还期限。 -/
theorem seizureRelease_iff (unrelated : FactStatus) (days : Nat) :
    seizureReleaseRule.expected unrelated days = .established ↔
      unrelated = .established ∧ days ≤ 3 := by
  simp [seizureReleaseRule, seizureReleaseWithin, FactStatus.and_eq_established_iff,
    ofBool_established]

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：查明无关后第3日允许、第4日越界。 -/
theorem seizureRelease_examples :
    seizureReleaseRule.expected .established 3 = .established ∧
    seizureReleaseRule.expected .established 4 = .negated ∧
    seizureReleaseRule.expected .undetermined 3 = .undetermined := by
  decide

/-! ## 第29条：勘验检查与调查实验 -/

@[legal_source] def art29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 29, "1"⟩
  quotation := "监察机关在调查过程中，可以直接或者指派、聘请具有专门知识的人在调查人员主持下进行勘验检查。勘验检查情况应当制作笔录，由参加勘验检查的人员和见证人签名或者盖章。"

@[legal_source] def art29p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 29, "2"⟩
  quotation := "必要时，监察机关可以进行调查实验。调查实验情况应当制作笔录，由参加实验的人员签名或者盖章。"

@[legal_model] structure InspectionFacts where
  inInvestigation : FactStatus
  directOrAppointedExpert : FactStatus
  presidedByInvestigator : FactStatus
  recordMade : FactStatus
  signedByParticipantsAndWitness : FactStatus

@[legal_model] def inspectionCompliant (f : InspectionFacts) : FactStatus :=
  FactStatus.all [f.inInvestigation, f.directOrAppointedExpert, f.presidedByInvestigator,
    f.recordMade, f.signedByParticipantsAndWitness]

@[legal_model] def inspectionRule : LegalModel (InspectionFacts → FactStatus) :=
  ⟨{ source := art29p1, methods := [.literal]
     conclusion := "调查过程中可直接或指派、聘请具有专门知识的人在调查人员主持下勘验检查；应制作笔录并由参加人员和见证人签名或盖章。"
     scopeNote := "仅核第29条第1款条件与笔录要件，不判断专门知识资格、勘验结论或见证人具体身份。"
     externalFacts := ["调查过程中、直接或指派聘请、专门知识、调查人员主持、笔录及签名盖章。"] },
   inspectionCompliant⟩

/-- 防误报；不作为缺陷入库；待法学复核。第29条第1款条件与笔录签名要件须全部成立。 -/
theorem inspectionCompliant_iff (f : InspectionFacts) :
    inspectionRule.expected f = .established ↔
      f.inInvestigation = .established ∧ f.directOrAppointedExpert = .established ∧
      f.presidedByInvestigator = .established ∧ f.recordMade = .established ∧
      f.signedByParticipantsAndWitness = .established := by
  simp [inspectionRule, inspectionCompliant, FactStatus.all_eq_established_iff]

@[legal_model] structure ExperimentFacts where
  necessary : FactStatus
  recordMade : FactStatus
  signedByParticipants : FactStatus

@[legal_model] def experimentCompliant (f : ExperimentFacts) : FactStatus :=
  FactStatus.all [f.necessary, f.recordMade, f.signedByParticipants]

@[legal_model] def experimentRule : LegalModel (ExperimentFacts → FactStatus) :=
  ⟨{ source := art29p2, methods := [.literal]
     conclusion := "必要时可进行调查实验；应制作笔录并由参加实验的人员签名或盖章。"
     scopeNote := "仅核第29条第2款必要性与笔录要件，不判断实验方法、必要性程度或见证人要求。"
     externalFacts := ["必要性、实验笔录制作及参加实验人员签名盖章。"] }, experimentCompliant⟩

/-- 防误报；不作为缺陷入库；待法学复核。第29条第2款必要性、笔录与签名要件须全部成立。 -/
theorem experimentCompliant_iff (f : ExperimentFacts) :
    experimentRule.expected f = .established ↔
      f.necessary = .established ∧ f.recordMade = .established ∧
      f.signedByParticipants = .established := by
  simp [experimentRule, experimentCompliant, FactStatus.all_eq_established_iff]

/-! ## 第30条：鉴定 -/

@[legal_source] def art30Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 30, "1"⟩
  quotation := "监察机关在调查过程中，对于案件中的专门性问题，可以指派、聘请有专门知识的人进行鉴定。鉴定人进行鉴定后，应当出具鉴定意见，并且签名。"

@[legal_model] structure AppraisalFacts where
  inInvestigation : FactStatus
  specializedIssue : FactStatus
  expertAppointed : FactStatus
  opinionIssuedAndSigned : FactStatus

@[legal_model] def appraisalCompliant (f : AppraisalFacts) : FactStatus :=
  FactStatus.all [f.inInvestigation, f.specializedIssue, f.expertAppointed,
    f.opinionIssuedAndSigned]

@[legal_model] def appraisalRule : LegalModel (AppraisalFacts → FactStatus) :=
  ⟨{ source := art30Text, methods := [.literal]
     conclusion := "调查过程中对案件专门性问题，可指派、聘请有专门知识的人鉴定；鉴定人应出具鉴定意见并签名。"
     scopeNote := "仅核第30条条件及鉴定意见形式要件，不判断专门知识资格、鉴定意见证明力或重新鉴定。"
     externalFacts := ["调查过程中、专门性问题、指派或聘请有专门知识的人、鉴定意见及签名。"] },
   appraisalCompliant⟩

/-- 防误报；不作为缺陷入库；待法学复核。第30条各项条件及鉴定意见签名须全部成立。 -/
theorem appraisalCompliant_iff (f : AppraisalFacts) :
    appraisalRule.expected f = .established ↔
      f.inInvestigation = .established ∧ f.specializedIssue = .established ∧
      f.expertAppointed = .established ∧ f.opinionIssuedAndSigned = .established := by
  simp [appraisalRule, appraisalCompliant, FactStatus.all_eq_established_iff]

/-! ## 第31条：技术调查措施 -/

@[legal_source] def art31p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 31, "1"⟩
  quotation := "监察机关调查涉嫌重大贪污贿赂等职务犯罪，根据需要，经过严格的批准手续，可以采取技术调查措施，按照规定交有关机关执行。"

@[legal_source] def art31p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 31, "2"⟩
  quotation := "批准决定应当明确采取技术调查措施的种类和适用对象，自签发之日起三个月以内有效；对于复杂、疑难案件，期限届满仍有必要继续采取技术调查措施的，经过批准，有效期可以延长，每次不得超过三个月。对于不需要继续采取技术调查措施的，应当及时解除。"

@[legal_model] structure TechnicalAuthorityFacts where
  majorCorruptionBriberyDutyCrime : FactStatus
  necessary : FactStatus
  strictApproval : FactStatus
  handedToDesignatedOrgan : FactStatus

@[legal_model] def technicalAuthorized (f : TechnicalAuthorityFacts) : FactStatus :=
  FactStatus.all [f.majorCorruptionBriberyDutyCrime, f.necessary, f.strictApproval,
    f.handedToDesignatedOrgan]

@[legal_model] def technicalAuthorityRule :
    LegalModel (TechnicalAuthorityFacts → FactStatus) :=
  ⟨{ source := art31p1, methods := [.literal]
     conclusion := "调查涉嫌重大贪污贿赂等职务犯罪，根据需要并经严格批准手续，可采取技术调查措施，按规定交有关机关执行。"
     scopeNote := "仅核第31条第1款授权条件，不判断严格批准的具体层级与手续、措施种类或执行机关行为。"
     externalFacts := ["案件性质、需要、严格批准手续、按规定交有关机关执行。"] },
   technicalAuthorized⟩

/-- 防误报；不作为缺陷入库；待法学复核。第31条第1款四项条件均成立才符合建模条件。 -/
theorem technicalAuthority_iff (f : TechnicalAuthorityFacts) :
    technicalAuthorityRule.expected f = .established ↔
      f.majorCorruptionBriberyDutyCrime = .established ∧ f.necessary = .established ∧
      f.strictApproval = .established ∧ f.handedToDesignatedOrgan = .established := by
  simp [technicalAuthorityRule, technicalAuthorized, FactStatus.all_eq_established_iff]

@[legal_model] structure TechnicalFacts where
  decisionSpecifiesKindAndTarget : FactStatus
  monthsSinceIssuance : Nat
  complexOrDifficultCase : FactStatus
  stillNecessaryAtExpiry : FactStatus
  extensionApproval : FactStatus
  extensionMonths : Nat
  noLongerNeeded : FactStatus
  timelyReleased : FactStatus

/-- 第31条第2款前段：批准决定明确种类对象，自签发之日起三个月以内有效。 -/
@[legal_model] def technicalInitialValid (f : TechnicalFacts) : FactStatus :=
  f.decisionSpecifiesKindAndTarget.and
    (FactStatus.ofBool (decide (f.monthsSinceIssuance ≤ 3)))

@[legal_model] def technicalInitialRule : LegalModel (TechnicalFacts → FactStatus) :=
  ⟨{ source := art31p2, methods := [.literal]
     conclusion := "批准决定应明确技术调查措施的种类和适用对象，自签发之日起三个月以内有效；按整月口径核对，三个月含本数。"
     scopeNote := "仅核批准决定内容与初始有效期的整月数；日历月实际天数、起止日及三个月按90日或92日等口径待法学复核。"
     assumptions := ["以签发后经过的整月数计，三个月含本数；不判断具体日历日期换算。"]
     externalFacts := ["批准决定是否明确种类与适用对象、签发日期及经过月数。"] },
   technicalInitialValid⟩

/-- 第31条第2款中段：复杂疑难案件期限届满仍有必要，经批准可延长，每次不超过三个月。 -/
@[legal_model] def technicalExtensionValid (f : TechnicalFacts) : FactStatus :=
  FactStatus.all [f.complexOrDifficultCase, f.stillNecessaryAtExpiry,
    f.extensionApproval, FactStatus.ofBool (decide (0 < f.extensionMonths ∧ f.extensionMonths ≤ 3))]

@[legal_model] def technicalExtensionRule : LegalModel (TechnicalFacts → FactStatus) :=
  ⟨{ source := art31p2, methods := [.literal]
     conclusion := "复杂、疑难案件期限届满仍有必要继续采取技术调查措施的，经过批准可延长，每次不得超过三个月；按整月口径且每次延长期须为正。"
     scopeNote := "仅核每次延长的条件与单次三个月上限，不推断可分次延长次数、累计总上限或具体日期换算。"
     assumptions := ["延长期间以整月计，每次延长须大于零且不超过三个月。"]
     externalFacts := ["复杂疑难案件、期限届满时仍有必要、批准及拟延长月数。"] },
   technicalExtensionValid⟩

/-- 第31条第2款末段：不需要继续采取时，应当及时解除。 -/
@[legal_model] def technicalReleaseCompliance (noLongerNeeded timelyReleased : FactStatus) : FactStatus :=
  noLongerNeeded.not.or timelyReleased

@[legal_model] def technicalReleaseRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art31p2, methods := [.literal]
     conclusion := "不需要继续采取技术调查措施时，应当及时解除。"
     scopeNote := "仅核解除义务触发与及时解除事实，不判断及时性的具体时限或解除程序。"
     externalFacts := ["是否不需要继续采取及是否及时解除。"] }, technicalReleaseCompliance⟩

/-- 防误报；不作为缺陷入库；待法学复核。批准决定内容齐备且自签发起不超过三个月才满足初始有效期模型。 -/
theorem technicalInitial_iff (f : TechnicalFacts) :
    technicalInitialRule.expected f = .established ↔
      f.decisionSpecifiesKindAndTarget = .established ∧ f.monthsSinceIssuance ≤ 3 := by
  simp [technicalInitialRule, technicalInitialValid, FactStatus.and_eq_established_iff,
    ofBool_established]

/-- 防误报；不作为缺陷入库；待法学复核。复杂疑难、期满仍有必要、批准及每次延长为正且不超过三个月须同时成立。 -/
theorem technicalExtension_iff (f : TechnicalFacts) :
    technicalExtensionRule.expected f = .established ↔
      f.complexOrDifficultCase = .established ∧ f.stillNecessaryAtExpiry = .established ∧
      f.extensionApproval = .established ∧ 0 < f.extensionMonths ∧
      f.extensionMonths ≤ 3 := by
  by_cases h1 : 0 < f.extensionMonths <;>
    by_cases h2 : f.extensionMonths ≤ 3 <;>
    simp [technicalExtensionRule, technicalExtensionValid, FactStatus.all_eq_established_iff,
      FactStatus.ofBool, h1, h2]

/-- 防误报；不作为缺陷入库；待法学复核。不需要继续时已及时解除即满足；不需解除时不触发。 -/
theorem technicalRelease_iff (needed released : FactStatus) :
    technicalReleaseRule.expected needed released = .established ↔
      needed = .negated ∨ released = .established := by
  cases needed <;> cases released <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。合成边界：初始3个月有效、4个月越界；每次延长3个月允许、4个月或0越界。 -/
theorem technicalDuration_examples :
    technicalInitialValid
        ⟨.established, 3, .established, .established, .established, 1,
          .negated, .established⟩ = .established ∧
    technicalInitialValid
        ⟨.established, 4, .established, .established, .established, 1,
          .negated, .established⟩ = .negated ∧
    technicalExtensionValid
        ⟨.established, 1, .established, .established, .established, 3,
          .negated, .established⟩ = .established ∧
    technicalExtensionValid
        ⟨.established, 1, .established, .established, .established, 4,
          .negated, .established⟩ = .negated ∧
    technicalExtensionValid
        ⟨.established, 1, .established, .established, .established, 0,
          .negated, .established⟩ = .negated := by
  decide

/-! ## 第32条：通缉 -/

@[legal_source] def art32Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 32, "1"⟩
  quotation := "依法应当留置的被调查人如果在逃，监察机关可以决定在本行政区域内通缉，由公安机关发布通缉令，追捕归案。通缉范围超出本行政区域的，应当报请有权决定的上级监察机关决定。"

@[legal_model] structure WantedFacts where
  shouldBeDetained : FactStatus
  atLarge : FactStatus
  beyondAdministrativeRegion : FactStatus
  superiorDecision : FactStatus

@[legal_model] def wantedLawful (f : WantedFacts) : FactStatus :=
  FactStatus.all [f.shouldBeDetained, f.atLarge,
    f.beyondAdministrativeRegion.not.or f.superiorDecision]

@[legal_model] def wantedRule : LegalModel (WantedFacts → FactStatus) :=
  ⟨{ source := art32Text, methods := [.literal, .systematic]
     conclusion := "依法应当留置的被调查人在逃，监察机关可决定在本行政区域内通缉并由公安机关发布通缉令追捕归案；范围超出本行政区域的，应报请有权决定的上级监察机关决定。"
     scopeNote := "仅核第32条通缉决定条件与跨区域报请要求，不判断公安机关发布通缉令程序或追捕措施。"
     assumptions := ["未超出本行政区域时不触发上级决定要件。"]
     externalFacts := ["依法应当留置、在逃、通缉范围是否超出本行政区域及上级有权机关决定。"] },
   wantedLawful⟩

/-- 防误报；不作为缺陷入库；待法学复核。应当留置且在逃，超出本行政区域还须上级有权机关决定。 -/
theorem wantedLawful_iff (f : WantedFacts) :
    wantedRule.expected f = .established ↔
      f.shouldBeDetained = .established ∧ f.atLarge = .established ∧
      (f.beyondAdministrativeRegion = .negated ∨ f.superiorDecision = .established) := by
  simp [wantedRule, wantedLawful, FactStatus.all_eq_established_iff,
    or_established, not_established_iff_negated]

/-! ## 第33条：限制出境 -/

@[legal_source] def art33Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_043", "2025-06-01", 33, "1"⟩
  quotation := "监察机关为防止被调查人及相关人员逃匿境外，经省级以上监察机关批准，可以对被调查人及相关人员采取限制出境措施，由公安机关依法执行。对于不需要继续采取限制出境措施的，应当及时解除。"

@[legal_model] structure ExitRestrictionFacts where
  preventFlightAbroad : FactStatus
  approvedByProvincialOrAbove : FactStatus
  investigatedOrRelatedPerson : FactStatus
  executedByPublicSecurity : FactStatus

@[legal_model] def exitRestrictionLawful (f : ExitRestrictionFacts) : FactStatus :=
  FactStatus.all [f.preventFlightAbroad, f.approvedByProvincialOrAbove,
    f.investigatedOrRelatedPerson, f.executedByPublicSecurity]

@[legal_model] def exitRestrictionRule : LegalModel (ExitRestrictionFacts → FactStatus) :=
  ⟨{ source := art33Text, methods := [.literal]
     conclusion := "为防止被调查人及相关人员逃匿境外，经省级以上监察机关批准，可对被调查人及相关人员采取限制出境措施，由公安机关依法执行；不需要继续采取时应当及时解除。"
     scopeNote := "仅核第33条前句目的、批准层级、对象范围与执行机关，不判断执行方式、期限或救济。"
     externalFacts := ["防止逃匿境外目的、省级以上批准、对象身份、公安机关依法执行。"] },
   exitRestrictionLawful⟩

/-- 防误报；不作为缺陷入库；待法学复核。第33条前句目的、省级以上批准、对象及公安执行均须成立。 -/
theorem exitRestriction_iff (f : ExitRestrictionFacts) :
    exitRestrictionRule.expected f = .established ↔
      f.preventFlightAbroad = .established ∧
      f.approvedByProvincialOrAbove = .established ∧
      f.investigatedOrRelatedPerson = .established ∧
      f.executedByPublicSecurity = .established := by
  simp [exitRestrictionRule, exitRestrictionLawful, FactStatus.all_eq_established_iff]

/-- 第33条后句：不需要继续采取限制出境措施时应当及时解除。 -/
@[legal_model] def exitReleaseCompliance (noLongerNeeded timelyReleased : FactStatus) : FactStatus :=
  noLongerNeeded.not.or timelyReleased

@[legal_model] def exitReleaseRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art33Text, methods := [.literal]
     conclusion := "不需要继续采取限制出境措施的，应当及时解除。"
     scopeNote := "仅核解除义务触发与及时解除事实，不判断及时性的具体时限或解除程序。"
     externalFacts := ["是否不需要继续采取及是否及时解除。"] }, exitReleaseCompliance⟩

/-- 防误报；不作为缺陷入库；待法学复核。不需要继续时已及时解除即满足；不需解除时不触发。 -/
theorem exitRelease_iff (needed released : FactStatus) :
    exitReleaseRule.expected needed released = .established ↔
      needed = .negated ∨ released = .established := by
  cases needed <;> cases released <;> decide

end CnLaw.Semantics.Constitutional.Supervision.CoerciveMeasures
