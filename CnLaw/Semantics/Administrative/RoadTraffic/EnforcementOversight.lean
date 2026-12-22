import CnLaw.Semantics.Administrative.RoadTraffic.EnforcementSafeguards
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国道路交通安全法》执法监督与轻微违法放行
2021-04-29 修正并施行。第82、84、85、87条选段。
https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html

依次核对缴库、层级监督、受理线索与放行。
每次核同一笔款、同一案件或同一监督事项。主体或场景不符、证据冲突时，
适用性输入分别取否或未定，均不作实体结论。否定只针对所问的条件或缺漏。
-/

namespace CnLaw.Semantics.Administrative.RoadTraffic.EnforcementOversight
open CnLaw CnLaw.Organization

open CnLaw.Semantics.RoadTraffic.EnforcementSafeguards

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

@[legal_model] def investigation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 85 "2"
       "收到检举、控告的机关，应当依据职责及时查处。"
     methods := [.literal]
     conclusion := "收到相应线索与职责范围共同确定该机关及时查处的义务。"
     externalFacts := ["是否为机关且线索属本款类别、是否收到检举、是否收到控告、事项是否属其查处职责。"]
     scopeNote := "仅核本句查处义务，不推定指控属实，也不排除转送等其他义务。" },
   fun body report accusation remit =>
     -- 先取职责成立时的收件判断，再代入实际职责证据。
     withinScope body ((complaint.expected .established report accusation).and remit)⟩

/-- 把职责作为必要条件，可区分明确无职责与职责待查。 -/
theorem traffic_complaint_remit (s r a d : FactStatus) :
    investigation.expected s r a d =
      if s = .established then (r.or a).and d else .undetermined := by
  cases s <;> rfl

example : complaint.expected .negated .established .negated = .undetermined ∧
    investigation.expected .established .established .negated .negated = .negated ∧
    investigation.expected .established .established .negated .undetermined = .undetermined := by decide

/-- 沿用纠正义务中的违法判断，与轻微及未影响通行合取。 -/
@[legal_model] def release : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 87 "2"
       "对于情节轻微，未影响道路通行的，指出违法行为，给予口头警告后放行。"
     methods := [.literal]
     conclusion := "情节轻微与未影响通行须同时成立，才进入指出违法、口头警告后放行的程序。"
     externalFacts := ["主体、违法事实、情节轻微与否、通行是否受到影响。"]
     supporting := [⟨correction.reading.source, .relatedProvision, "沿用第一款主体及违法行为范围。"⟩]
     scopeNote := "输出为本句程序的适用性，违法作为必要条件而非判断前提，不推断其他处罚。" },
   fun actor violation minor affected =>
     withinScope actor ((correction.expected actor violation).and (minor.and affected.not))⟩

/-- 证明程序适用和明确不适用的边界，缺证时不能推定未影响通行。 -/
theorem traffic_release_route (a v m i : FactStatus) :
    (release.expected a v m i = .established ↔
      a = .established ∧ v = .established ∧ m = .established ∧ i = .negated) ∧
    (release.expected a v m i = .negated ↔
      a = .established ∧ (v = .negated ∨ m = .negated ∨ i = .established)) := by
  cases a <;> cases v <;> cases m <;> cases i <;> decide

example : (releaseCheck.expected .established .undetermined .negated .negated
      .undetermined .undetermined).1 = .undetermined ∧
    release.expected .established .undetermined .negated .negated = .negated ∧
    release.expected .established .undetermined .established .negated = .undetermined := by decide

example : supervision.expected .established .established .established =
    (.established, .negated) := rfl
example : treasury.expected .fine .established (some 1) (some 0) = .established := rfl

-- 依正文顺序同时锁定主引和辅引位置。
example :
    let loc := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    let positions := fun r : Interpretation.Reading LawSource.SourceText =>
      (loc r.source, r.supporting.map (fun e => loc e.source))
    [positions receipts.reading,
     positions treasury.reading,
     positions supervision.reading, positions investigation.reading, positions release.reading] =
    [((82, "1"), []), ((82, "1"), []), ((84, "3"), []), ((85, "2"), []),
     ((87, "2"), [(87, "1")])] := by rfl

end CnLaw.Semantics.Administrative.RoadTraffic.EnforcementOversight
