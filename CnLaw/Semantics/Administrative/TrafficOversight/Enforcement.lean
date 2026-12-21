import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国道路交通安全法》执法监督与轻微违法放行
2021-04-29 修正并施行。第82条后段至第87条选段。
https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html

依次核对缴库、回避、层级监督、受理线索、罚款考核与放行。
每次核同一笔款、同一案件或同一监督事项。主体或场景不符、证据冲突时，
适用性输入分别取否或未定，均不作实体结论。否定只针对所问的条件或缺漏。
-/

namespace CnLaw.Semantics.TrafficOversight
open CnLaw CnLaw.Organization

/-- 三值运算的适用域保护。仅在已确认适用时传回判断。 -/
@[legal_auxiliary "跨规则复用的三值输入保护，未确认适用时不投射内部结果"]
def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 两类款项均须全部上缴。 -/
@[legal_model, legal_non_action] inductive Receipt where
  /-- 收缴的罚款 -/
  | fine
  /-- 依法没收的违法所得 -/
  | proceeds
  deriving DecidableEq, Repr

@[legal_model] def receipts : LegalModel (List Receipt) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 82 "1"
       "收缴的罚款以及依法没收的违法所得，应当全部上缴国库。"
     methods := [.literal]
     conclusion := "两类款项均须全部上缴。"
     scopeNote := "只列本句所指类别，归类事实另核。" },
   [.fine, .proceeds]⟩

@[legal_model] def receiptsTerms : LegalModel.EnumerationMapping receipts :=
  { entries := [("收缴的罚款", [.fine]), ("依法没收的违法所得", [.proceeds])] }

/-- 同一笔款的应缴额与已入库额均为整数分。金额缺失、零基数或超额记账
不能证明本笔已足额缴库或尚有缺口，须核对归属及账目。 -/
@[legal_model] def treasury :
    LegalModel (Receipt → FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 82 "1"
       "收缴的罚款以及依法没收的违法所得，应当全部上缴国库。"
     methods := [.literal]
     conclusion := "对每一笔应缴款核对全额，少缴一分也有缺口。"
     assumptions := ["按分记账。零基数或超额记录转核账，不由账面异常推断违法。"]
     externalFacts := ["主体、款项归类、实际收缴或依法没收的金额、归属本笔的入库额。"]
     scopeNote := "只查交管部门本笔缴库缺口，不判断收缴权限或缴款期限。" },
   fun kind inScope due paid => withinScope inScope <|
     match due, paid with
     | some d, some p =>
       if kind ∈ receipts.expected ∧ 0 < d ∧ p ≤ d then .ofBool (decide (p < d))
       else .undetermined
     | _, _ => .undetermined⟩

/-- 肯定和否定的完整判据，覆盖零分、一分和任意金额。 -/
theorem traffic_treasury_shortfall (k : Receipt) (s : FactStatus) (d p : Nat) :
    (treasury.expected k s (some d) (some p) = .established ↔
      s = .established ∧ p < d) ∧
    (treasury.expected k s (some d) (some p) = .negated ↔
      s = .established ∧ 0 < d ∧ p = d) := by
  cases k <;> cases s <;> simp [treasury, receipts, withinScope] <;>
    split <;> simp [FactStatus.ofBool] <;> (try split) <;> simp_all <;> omega

/-- 缺任一金额均不能以零补齐。 -/
theorem traffic_treasury_missing (k : Receipt) (s : FactStatus) (v : Option Nat) :
    treasury.expected k s none v = .undetermined ∧
    treasury.expected k s v none = .undetermined := by
  cases s <;> cases v <;> constructor <;> rfl

/-- 对任一正应缴额，少一分、有足额凭据和多记一分的结果各异。 -/
theorem traffic_treasury_cent (k : Receipt) (n : Nat) :
    treasury.expected k .established (some (n + 1)) (some n) = .established ∧
    treasury.expected k .established (some (n + 1)) (some (n + 1)) = .negated ∧
    treasury.expected k .established (some (n + 1)) (some (n + 2)) = .undetermined := by
  cases k <;> simp [treasury, receipts, withinScope, FactStatus.ofBool]

/-- 违法行为和事故是并列案类，任一即可进入回避审查。 -/
@[legal_model, legal_non_action] inductive Matter where
  /-- 道路交通安全违法行为 -/
  | offence
  /-- 交通事故 -/
  | accident
  deriving DecidableEq, Repr

@[legal_model] def matters : LegalModel (List Matter) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 83 "1"
       "交通警察调查处理道路交通安全违法行为和交通事故，有下列情形之一的，应当回避："
     methods := [.literal]
     conclusion := "违法行为和事故是并列案类，任一即可进入回避审查。"
     scopeNote := "只列本句所指类别，归类事实另核。" },
   [.offence, .accident]⟩

@[legal_model] def mattersTerms : LegalModel.EnumerationMapping matters :=
  { entries := [("道路交通安全违法行为", [.offence]), ("交通事故", [.accident])] }

/-- 当事人身份和当事人近亲属身份各自足够。 -/
@[legal_model, legal_non_action] inductive PartyTie where
  /-- 本案的当事人 -/
  | party
  /-- 当事人的近亲属 -/
  | kin
  deriving DecidableEq, Repr

@[legal_model] def ties : LegalModel (List PartyTie) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 83 "1.1"
       "（一）是本案的当事人或者当事人的近亲属；"
     methods := [.literal]
     conclusion := "当事人身份和当事人近亲属身份各自足够。"
     scopeNote := "只列本句所指类别，归类事实另核。" },
   [.party, .kin]⟩

@[legal_model] def tiesTerms : LegalModel.EnumerationMapping ties :=
  { entries := [("本案的当事人", [.party]), ("当事人的近亲属", [.kin])] }

/-- 本人和近亲属任一有利害关系即符合本项。 -/
@[legal_model, legal_non_action] inductive InterestHolder where
  /-- 本人 -/
  | officer
  /-- 其近亲属 -/
  | kin
  deriving DecidableEq, Repr

@[legal_model] def holders : LegalModel (List InterestHolder) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 83 "1.2"
       "（二）本人或者其近亲属与本案有利害关系；"
     methods := [.literal]
     conclusion := "本人和近亲属任一有利害关系即符合本项。"
     scopeNote := "只列本句所指类别，归类事实另核。" },
   [.officer, .kin]⟩

@[legal_model] def holdersTerms : LegalModel.EnumerationMapping holders :=
  { entries := [("本人", [.officer]), ("其近亲属", [.kin])] }

@[legal_model] def otherTie : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 83 "1.3"
       "（三）与本案当事人有其他关系，可能影响案件的公正处理。"
     methods := [.literal]
     conclusion := "其他关系还须可能影响公正，两者缺一不可。"
     scopeNote := "仅判断第三项，不代替前两项。" },
   fun related risk => related.and risk⟩

@[legal_model] structure RecusalFacts where
  /-- 是否为调查处理该案的交通警察，且案类归属已核准。 -/
  handling : FactStatus
  /-- 分别核实两种身份。 -/
  identity : PartyTie → FactStatus
  /-- 分别核实两类人与本案的利害关系。 -/
  interest : InterestHolder → FactStatus
  /-- 与当事人有其他关系。 -/
  related : FactStatus
  /-- 该关系可能影响公正处理。 -/
  risk : FactStatus

@[legal_model] def recusal : LegalModel (Matter → RecusalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 83 "1"
       "交通警察调查处理道路交通安全违法行为和交通事故，有下列情形之一的，应当回避："
     methods := [.literal]
     conclusion := "三项任一成立即须回避，其余项待核不阻断。"
     externalFacts := ["办案身份、案类及各项事实分别核定。"]
     supporting := [⟨ties.reading.source, .relatedProvision, "身份。"⟩,
       ⟨holders.reading.source, .relatedProvision, "利害关系。"⟩,
       ⟨otherTie.reading.source, .relatedProvision, "其他关系与公正风险。"⟩]
     scopeNote := "不推断亲属范围、回避决定程序或案件效力。" },
   fun m x =>
     let first := ties.expected.foldr (fun t acc => (x.identity t).or acc) .negated
     let second := holders.expected.foldr (fun t acc => (x.interest t).or acc) .negated
     withinScope (x.handling.and (.ofBool (decide (m ∈ matters.expected))))
       (first.or (second.or (otherTie.expected x.related x.risk)))⟩

/-- 第三项不要求实际发生不公。仅有关系而风险待查时，本项待定。 -/
theorem traffic_other_tie_test (r p : FactStatus) :
    (otherTie.expected r p = .established ↔ r = .established ∧ p = .established) ∧
    (otherTie.expected r p = .negated ↔ r = .negated ∨ p = .negated) := by
  cases r <;> cases p <;> decide

@[legal_auxiliary "三值析取的通用真值引理"] private theorem traffic_or_true (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 两类案件共用同一组独立充分事由。 -/
theorem traffic_recusal_required (m : Matter) (x : RecusalFacts) :
    recusal.expected m x = .established ↔ x.handling = .established ∧
      (x.identity .party = .established ∨ x.identity .kin = .established ∨
       x.interest .officer = .established ∨ x.interest .kin = .established ∨
       x.related = .established ∧ x.risk = .established) := by
  cases m <;> by_cases hs : x.handling = .established <;>
    simp [recusal, matters, ties, holders, otherTie, withinScope, FactStatus.ofBool,
      traffic_or_true, FactStatus.and_eq_established_iff,
      or_assoc, hs]

/-- 未确认办案身份或尚有未排除的事由时，不得径作全部事由均否的判断。 -/
theorem traffic_recusal_negative (m : Matter) (x : RecusalFacts) :
    recusal.expected m x = .negated ↔ x.handling = .established ∧
      x.identity .party = .negated ∧ x.identity .kin = .negated ∧
      x.interest .officer = .negated ∧ x.interest .kin = .negated ∧
      (x.related = .negated ∨ x.risk = .negated) := by
  cases m <;> by_cases hs : x.handling = .established <;>
    simp [recusal, matters, ties, holders, withinScope, FactStatus.ofBool,
      FactStatus.and_eq_established_iff, FactStatus.or_eq_negated_iff,
      (fun a b => (traffic_other_tie_test a b).2), and_assoc, hs]

@[legal_model] def supervision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 84 "3"
       "上级公安机关交通管理部门应当对下级公安机关交通管理部门的执法活动进行监督。"
     methods := [.literal]
     conclusion := "上级对下级的执法活动负监督义务，履行不消灭原来的义务。"
     externalFacts := ["双方为有上下级关系的交管部门、事项属下级执法活动、是否已经监督。"]
     scopeNote := "仅查交管部门上下级监督，不处理其他机关职权。" },
   fun hierarchy enforcement supervised =>
     let duty := withinScope hierarchy enforcement
     (duty, withinScope hierarchy (enforcement.and supervised.not))⟩

/-- 输出依次为监督义务与该义务已触发而未履行。 -/
theorem traffic_supervision_duty (h e s : FactStatus) :
    supervision.expected h e s =
      if h ≠ .established then (.undetermined, .undetermined)
      else (e, if e = .negated ∨ s = .established then .negated
               else if e = .established ∧ s = .negated then .established else .undetermined) := by
  cases h <;> cases e <;> cases s <;> decide

/-- 机关收到任一类线索均需按职责判断。 -/
@[legal_model, legal_non_action] inductive Submission where
  /-- 检举 -/
  | report
  /-- 控告 -/
  | accusation
  deriving DecidableEq, Repr

@[legal_model] def submissions : LegalModel (List Submission) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 85 "2"
       "收到检举、控告的机关，应当依据职责及时查处。"
     methods := [.literal]
     conclusion := "机关收到任一类线索均需按职责判断。"
     scopeNote := "只列本句所指类别，归类事实另核。" },
   [.report, .accusation]⟩

@[legal_model] def submissionsTerms : LegalModel.EnumerationMapping submissions :=
  { entries := [("检举", [.report]), ("控告", [.accusation])] }

@[legal_model] def investigation : LegalModel (Submission → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 85 "2"
       "收到检举、控告的机关，应当依据职责及时查处。"
     methods := [.literal]
     conclusion := "收到相应线索与职责范围共同确定该机关及时查处的义务。"
     externalFacts := ["是否为机关且线索属本款类别、是否收到、事项是否属其查处职责。"]
     scopeNote := "仅核本句查处义务，不推定指控属实，也不排除转送等其他义务。" },
   fun kind competentBody received remit =>
     let listed := FactStatus.ofBool (decide (kind ∈ submissions.expected))
     withinScope competentBody (listed.and (received.and remit))⟩

/-- 线索到达和职责归属不能互相代替。 -/
theorem traffic_complaint_remit (k : Submission) (s r d : FactStatus) :
    (investigation.expected k s r d = .established ↔
      s = .established ∧ r = .established ∧ d = .established) ∧
    (investigation.expected k s r d = .negated ↔
      s = .established ∧ (r = .negated ∨ d = .negated)) := by
  cases k <;> cases s <;> cases r <;> cases d <;> decide

/-- 罚款指标禁令同时涵盖直接和变相两种形式。 -/
@[legal_model, legal_non_action] inductive QuotaForm where
  /-- 下达 -/
  | direct
  /-- 变相下达 -/
  | disguised
  deriving DecidableEq, Repr

@[legal_model] def quotaForms : LegalModel (List QuotaForm) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 86 "1"
       "任何单位不得给公安机关交通管理部门下达或者变相下达罚款指标"
     methods := [.literal]
     conclusion := "罚款指标禁令同时涵盖直接和变相两种形式。"
     scopeNote := "只列本句所指类别，归类事实另核。" },
   [.direct, .disguised]⟩

@[legal_model] def quotaFormsTerms : LegalModel.EnumerationMapping quotaForms :=
  { entries := [("下达", [.direct]), ("变相下达", [.disguised])] }

@[legal_model] def quotaBan : LegalModel (FactStatus → (QuotaForm → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 86 "1"
       "任何单位不得给公安机关交通管理部门下达或者变相下达罚款指标"
     methods := [.literal]
     conclusion := "任一形式成立即命中禁令，不要求直接下达。"
     externalFacts := ["发令方是单位且对象是交管部门、各形式下达罚款指标的事实。"]
     scopeNote := "仅查单位对交管部门下达罚款指标。" },
   fun parties issued => withinScope parties
     (quotaForms.expected.foldr (fun form acc => (issued form).or acc) .negated)⟩

@[legal_model] def assessmentBan : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 86 "1"
       "公安机关交通管理部门不得以罚款数额作为考核交通警察的标准。"
     methods := [.literal]
     conclusion := "交管部门正式采用罚款数额作为交通警察考核标准即命中，无须已开展考核或另有罚款指标。"
     externalFacts := ["双方身份、是否已正式采用罚款数额作为考核标准。考核是否开展仅供对照。"]
     scopeNote := "仅查交管部门对交通警察的考核标准，仅有草案不足以确认已采用。" },
   fun parties _assessmentStarted adopted => withinScope parties adopted⟩

/-- 无直接指标的证据不抵消变相指标，认定均无则需两者都排除。 -/
theorem traffic_quota_forms (s : FactStatus) (q : QuotaForm → FactStatus) :
    (quotaBan.expected s q = .established ↔ s = .established ∧
      (q .direct = .established ∨ q .disguised = .established)) ∧
    (quotaBan.expected s q = .negated ↔ s = .established ∧
      q .direct = .negated ∧ q .disguised = .negated) := by
  by_cases h : s = .established <;>
    simp [quotaBan, quotaForms, withinScope, h, traffic_or_true, FactStatus.or_eq_negated_iff]

/-- 主体适格时，结论与正式采用标准的证据状态一致，考核进度不影响三值结果。 -/
theorem traffic_assessment_by_adoption (s started adopted : FactStatus) :
    assessmentBan.expected s started adopted =
      if s = .established then adopted else .undetermined := by
  rfl

/-- 只有确认主体适格且排除正式采用该标准，才能否定命中考核禁令。 -/
theorem traffic_assessment_criterion (s a c : FactStatus) :
    (assessmentBan.expected s a c = .established ↔
      s = .established ∧ c = .established) ∧
    (assessmentBan.expected s a c = .negated ↔
      s = .established ∧ c = .negated) := by
  rw [traffic_assessment_by_adoption]
  cases s <;> simp

-- 标准已生效，首轮考核尚未开展或进度待核。旧实现分别误判为否定和待核。
example : assessmentBan.expected .established .negated .established = .established ∧
    assessmentBan.expected .established .undetermined .established = .established := by decide

-- 未开展考核不能排除已采用该标准。采用情况待核时仍须待核。
example (started : FactStatus) :
    assessmentBan.expected .established started .undetermined = .undetermined := by rfl

-- 两类指标均已排除，已开展考核且正式采用该标准，仍命中考核禁令。
example : quotaBan.expected .established (fun _ => .negated) = .negated ∧
    assessmentBan.expected .established .established .established = .established := by decide

@[legal_model] def correction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 87 "1"
       "公安机关交通管理部门及其交通警察对道路交通安全违法行为，应当及时纠正。"
     methods := [.literal]
     conclusion := "及时纠正义务由违法行为触发，轻微不排除纠正。"
     externalFacts := ["主体身份和道路交通安全违法行为。"]
     scopeNote := "只查交管部门及其交通警察的义务。" },
   fun actor violation => withinScope actor violation⟩

@[legal_model] def release : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 87 "2"
       "对于情节轻微，未影响道路通行的，指出违法行为，给予口头警告后放行。"
     methods := [.literal]
     conclusion := "情节轻微与未影响通行须同时成立，才进入指出违法、口头警告后放行的程序。"
     externalFacts := ["主体、违法事实、情节轻微与否、通行是否受到影响。"]
     supporting := [⟨correction.reading.source, .relatedProvision, "沿用第一款主体及违法行为范围。"⟩]
     scopeNote := "输出为本句程序的适用性，不推断其他处罚。" },
   fun actor violation minor affected =>
     withinScope actor ((correction.expected actor violation).and (minor.and affected.not))⟩

@[legal_model] def releaseSteps : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 87 "2"
       "对于情节轻微，未影响道路通行的，指出违法行为，给予口头警告后放行。"
     methods := [.literal]
     conclusion := "对已经放行的案件，指出违法和口头警告均须在放行前完成。"
     externalFacts := ["相对于本次放行分别核定两步，事后补做不计入。"]
     scopeNote := "仅核放行前两步是否齐备，不由手续齐备推断本程序适用。" },
   fun pointedBefore warnedBefore => pointedBefore.and warnedBefore⟩

/-- 不适格主体不作结论。合法主体的纠正义务不依赖轻微程度。 -/
theorem traffic_correction_scope (a v : FactStatus) :
    (correction.expected a v = .established ↔ a = .established ∧ v = .established) ∧
    (correction.expected a v = .negated ↔ a = .established ∧ v = .negated) := by
  cases a <;> cases v <;> decide

/-- 证明程序适用和明确不适用的边界，缺证时不能推定未影响通行。 -/
theorem traffic_release_route (a v m i : FactStatus) :
    (release.expected a v m i = .established ↔
      a = .established ∧ v = .established ∧ m = .established ∧ i = .negated) ∧
    (release.expected a v m i = .negated ↔
      a = .established ∧ (v = .negated ∨ m = .negated ∨ i = .established)) := by
  cases a <;> cases v <;> cases m <;> cases i <;> decide

/-- 轻微违法仍须及时纠正，影响通行待核时只能确定前一项义务。 -/
theorem traffic_minor_correction (i : FactStatus) :
    correction.expected .established .established = .established ∧
    release.expected .established .established .established i = i.not := by
  cases i <;> decide

/-- 已放行时只做一步不足。 -/
theorem traffic_before_release (p w : FactStatus) :
    (releaseSteps.expected p w = .established ↔ p = .established ∧ w = .established) ∧
    (releaseSteps.expected p w = .negated ↔ p = .negated ∨ w = .negated) := by
  cases p <;> cases w <;> decide

example : release.expected .established .established .established .negated = .established ∧
    releaseSteps.expected .established .negated = .negated := by decide

-- 依正文顺序同时锁定主引和辅引位置。
example :
    let loc := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    let positions := fun r : Interpretation.Reading LawSource.SourceText =>
      (loc r.source, r.supporting.map (fun e => loc e.source))
    [positions receipts.reading,
     positions treasury.reading,
     positions matters.reading,
     positions ties.reading,
     positions holders.reading,
     positions otherTie.reading,
     positions recusal.reading,
     positions supervision.reading,
     positions submissions.reading,
     positions investigation.reading,
     positions quotaForms.reading,
     positions quotaBan.reading,
     positions assessmentBan.reading,
     positions correction.reading,
     positions release.reading,
     positions releaseSteps.reading] =
    [((82, "1"), []),
     ((82, "1"), []),
     ((83, "1"), []),
     ((83, "1.1"), []),
     ((83, "1.2"), []),
     ((83, "1.3"), []),
     ((83, "1"), [(83, "1.1"), (83, "1.2"), (83, "1.3")]),
     ((84, "3"), []),
     ((85, "2"), []),
     ((85, "2"), []),
     ((86, "1"), []),
     ((86, "1"), []),
     ((86, "1"), []),
     ((87, "1"), []),
     ((87, "2"), [(87, "1")]),
     ((87, "2"), [])] := by rfl

end CnLaw.Semantics.TrafficOversight
