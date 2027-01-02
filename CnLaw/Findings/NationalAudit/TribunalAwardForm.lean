import CnLaw.Kernel.Interpretation
import CnLaw.Findings.NationalAudit.CriminalProcedural
import CnLaw.Semantics.Procedural.Arbitration.ForeignReview

/-!
# 仲裁法第 67、78、82、89 条，特别组庭的裁决书是否还须盖机构印章？

沿用初筛的两种办案方式，区分有无办案机构、是否实际盖章和第 78 条的转引范围。
限已核实组成人员、已按第 66 条形成裁决的同一案件。签名表须逐人录入。
第 82 条的选择条件和备案另列。两种读法都只核对第 67 条中的文书要求。
-/

namespace CnLaw.Findings.NationalAudit.TribunalAwardForm

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Findings.NationalAudit.CriminalProcedural
open CnLaw.Semantics.Arbitration.ForeignReview

structure Member where
  signed : FactStatus
  dissents : FactStatus

/-- 第 67 条末句允许对裁决持不同意见者不签名。 -/
def signature (m : Member) : FactStatus := m.signed.or m.dissents

theorem signature_iff (m : Member) :
    signature m = .established ↔ m.signed = .established ∨ m.dissents = .established :=
  FactStatus.or_eq_established_iff _ _

theorem signature_missing_iff (m : Member) :
    signature m = .negated ↔ m.signed = .negated ∧ m.dissents = .negated :=
  FactStatus.or_eq_negated_iff _ _

theorem dissent_unknown :
    signature ⟨.negated, .undetermined⟩ = .undetermined ∧
    signature ⟨.established, .undetermined⟩ = .established ∧
    signature ⟨.undetermined, .established⟩ = .established := by decide

/-- core 为仲裁请求、裁决结果、费用负担、裁决日期四项齐备的查证结果。
    omitBoth 专指双方协议不愿写明争议事实和裁决理由。 -/
structure Record where
  core : FactStatus
  facts : FactStatus
  reasons : FactStatus
  omitBoth : FactStatus
  first : Member
  rest : List Member

def panel (r : Record) : List Member := r.first :: r.rest

def common (r : Record) : FactStatus :=
  r.core.and ((r.omitBoth.or (r.facts.and r.reasons)).and
    (FactStatus.all ((panel r).map signature)))

theorem common_iff (r : Record) :
    common r = .established ↔
      r.core = .established ∧
      (r.omitBoth = .established ∨ r.facts = .established ∧ r.reasons = .established) ∧
      ∀ m ∈ panel r, m.signed = .established ∨ m.dissents = .established := by
  simp [common, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.all_eq_established_iff, signature_iff]

theorem common_rejected_iff (r : Record) :
    common r = .negated ↔
      r.core = .negated ∨
      (r.omitBoth = .negated ∧ (r.facts = .negated ∨ r.reasons = .negated)) ∨
      ∃ m ∈ panel r, m.signed = .negated ∧ m.dissents = .negated := by
  simp [common, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_negated_iff, signature_missing_iff]

inductive Reading where
  | whole
  | byNature
  deriving DecidableEq

/-- stamp 仅指承办本案的机构在该裁决书上盖章。初筛函数只查有无这样的机构。
    第 78 条如全项转引则无法补章，如按规范性质转引则只对机构仲裁查验印章。 -/
def stampCheck (how : Reading) (mode : ArbitrationMode) (stamp : FactStatus) : FactStatus :=
  if arbitrationArt67LiteralSealFeasible mode then stamp
  else match how with
    | .whole => .negated
    | .byNature => .established

def checkForm (how : Reading) (mode : ArbitrationMode) (stamp : FactStatus)
    (r : Record) : FactStatus :=
  (common r).and (stampCheck how mode stamp)

theorem institution_checks_stamp (name : String) (how : Reading) (stamp : FactStatus)
    (r : Record) :
    checkForm how (.institutional name) stamp r = (common r).and stamp := rfl

theorem institution_equivalent (name : String) (stamp : FactStatus) :
    EquivalentOn (fun _ : Record => True)
      (fun r => checkForm .whole (.institutional name) stamp r = .established)
      (fun r => checkForm .byNature (.institutional name) stamp r = .established) := by
  intro _ _
  exact Iff.rfl

theorem availability_insufficient (name : String) (r : Record) (how : Reading) :
    arbitrationArt67LiteralSealFeasible (.institutional name) = true ∧
    checkForm how (.institutional name) .negated r = .negated ∧
    (common r = .established →
      checkForm how (.institutional name) .undetermined r = .undetermined) := by
  refine ⟨rfl, FactStatus.and_negated _, ?_⟩
  intro h
  rw [institution_checks_stamp, h]
  rfl

theorem special_results (r : Record) (stamp : FactStatus) :
    checkForm .whole .adHoc stamp r = .negated ∧
    checkForm .byNature .adHoc stamp r = common r :=
  ⟨FactStatus.and_negated _, FactStatus.and_established _⟩

/-- 两项明确的相反结果与一方待核分开。 -/
theorem opposite_iff (r : Record) (stamp : FactStatus) :
    (checkForm .whole .adHoc stamp r = .negated ∧
      checkForm .byNature .adHoc stamp r = .established) ↔
      r.core = .established ∧
      (r.omitBoth = .established ∨ r.facts = .established ∧ r.reasons = .established) ∧
      ∀ m ∈ panel r, m.signed = .established ∨ m.dissents = .established := by
  rw [(special_results r stamp).1, (special_results r stamp).2, common_iff]
  simp

theorem same_result_iff (r : Record) (stamp : FactStatus) :
    checkForm .whole .adHoc stamp r = checkForm .byNature .adHoc stamp r ↔
      common r = .negated := by
  rw [(special_results r stamp).1, (special_results r stamp).2, eq_comm]

theorem no_substitute (r : Record) (m : Member) (hm : m ∈ panel r)
    (hu : m.signed = .negated) (ha : m.dissents = .negated)
    (mode : ArbitrationMode) (stamp : FactStatus) (how : Reading) :
    checkForm how mode stamp r = .negated := by
  have h := (common_rejected_iff r).mpr (Or.inr (Or.inr ⟨m, hm, hu, ha⟩))
  rw [checkForm, h, FactStatus.negated_and]

/-- 第 82 条特别路径。逐项报告选择条件、两种转引下的裁决书要求、备案。
    在选择条件未核实时，文书栏仍是对该假设情形的条件判断。 -/
structure Notice where
  formed : Ymd
  calendar : DaySchedule
  filed : Ymd
  association : FactStatus
  sent : Particular → FactStatus

def filedOnTime (n : Notice) : FactStatus :=
  filing.expected n.formed n.calendar n.filed n.association n.sent

structure Results where
  eligible : FactStatus
  whole : FactStatus
  byNature : FactStatus
  reported : FactStatus
  deriving DecidableEq

def review (c : Choice) (r : Record) (n : Notice) : Results :=
  ⟨(options.expected c).2, checkForm .whole .adHoc .negated r,
   checkForm .byNature .adHoc .negated r, filedOnTime n⟩

/-- 发生明确分歧的案件须另外具备第 82 条选择条件。 -/
theorem eligible_split_iff (c : Choice) (r : Record) (n : Notice) :
    ((review c r n).eligible = .established ∧ (review c r n).whole = .negated ∧
      (review c r n).byNature = .established) ↔
      (((c.foreignElement = .established ∧
          (c.maritime = .established ∨
           registeredEnterprise c.first = .established ∧ registeredEnterprise c.second = .established)) ∧
        written.expected c.clause c.preDispute c.postDispute = .established) ∧
        c.chinaSeat = .established ∧ c.qualifiedPanel = .established ∧
        c.followsAgreedRules = .established) ∧ common r = .established := by
  simp only [review, special_iff, (special_results r .negated).1,
    (special_results r .negated).2, true_and]

theorem notice_independent (c : Choice) (r s : Record) (n k : Notice) :
    (review c r n).whole = (review c r k).whole ∧
    (review c r n).byNature = (review c r k).byNature ∧
    (review c r n).reported = (review c s n).reported := ⟨rfl, rfl, rfl⟩

/-- 两家自贸试验区登记企业的涉外非海事纠纷，书面约定在中国特别组庭。 -/
def zoneCase : Choice :=
  let registered : Zone → FactStatus := fun z => if z = .pilot then .established else .negated
  ⟨.established, .negated, registered, registered, .established, .negated, .negated,
   .established, .established, .established⟩

/-- 两人签名，第三人的签名和异议分别查证。 -/
def three (third : Member) : Record :=
  let signer : Member := ⟨.established, .negated⟩
  ⟨.established, .established, .established, .negated, signer, [signer, third]⟩

def award : Record := three ⟨.negated, .established⟩

/-- 仅用于对照。假定 3 月 5 日组庭，6、9、10、11 日是工作日，7、8 日休息。 -/
def notice (day : Nat) : Notice :=
  ⟨⟨2026, 3, 5⟩, (fun d => if d.day = 7 ∨ d.day = 8 then .statutoryHoliday else .workday),
    ⟨2026, 3, day⟩, .established, (fun _ => .established)⟩

theorem eligible_disagreement :
    DisagreeOn (fun c : Choice => (options.expected c).2 = .established)
      (fun c => (review c award (notice 10)).whole = .established)
      (fun c => (review c award (notice 10)).byNature = .established) := by
  exact ⟨zoneCase, by decide, Or.inr ⟨by decide, by decide⟩⟩

theorem notice_boundary :
    review zoneCase award (notice 10) =
      ⟨.established, .negated, .established, .established⟩ ∧
    review zoneCase award (notice 11) =
      ⟨.established, .negated, .established, .negated⟩ ∧
    review zoneCase award { notice 10 with association := .undetermined } =
      ⟨.established, .negated, .established, .undetermined⟩ := by decide +kernel

theorem unsigned_third :
    review zoneCase (three ⟨.negated, .negated⟩) (notice 10) =
      ⟨.established, .negated, .negated, .established⟩ ∧
    review zoneCase (three ⟨.negated, .undetermined⟩) (notice 10) =
      ⟨.established, .negated, .undetermined, .established⟩ ∧
    arbitrationArt67PatchedFormFeasible .adHoc = true := by decide +kernel

theorem text_exception :
    let brief := { award with facts := .negated, reasons := .negated, omitBoth := .established }
    common brief = .established ∧
    common { brief with core := .negated } = .negated ∧
    common { brief with omitBoth := .negated } = .negated ∧
    common { brief with omitBoth := .undetermined } = .undetermined := by decide

theorem scope_checks :
    let c := { zoneCase with first := fun _ => .negated }
    (review c award (notice 10)).eligible = .negated ∧
    (review { c with maritime := .established } award (notice 10)).eligible = .established ∧
    (review { zoneCase with clause := .undetermined } award (notice 10)).eligible =
      .undetermined := by decide

end CnLaw.Findings.NationalAudit.TribunalAwardForm
