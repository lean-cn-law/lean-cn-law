-- @audit-support
import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Source
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static
open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

-- Independent test-only expected source pins and all 22 original source points.
-- Non-personnel rows are explicit empty rows, never absent points.
def expectedSelected : Selection := {
  source := editionFamily.source .amended2018 62 "1" "全国人民代表大会行使下列职权：（一）修改宪法；（二）监督宪法的实施；（三）制定和修改刑事、民事、国家机构的和其他的基本法律；（四）选举中华人民共和国主席、副主席；（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（七）选举国家监察委员会主任；（八）选举最高人民法院院长；（九）选举最高人民检察院检察长；（十）审查和批准国民经济和社会发展计划和计划执行情况的报告；（十一）审查和批准国家的预算和预算执行情况的报告；（十二）改变或者撤销全国人民代表大会常务委员会不适当的决定；（十三）批准省、自治区和直辖市的建置；（十四）决定特别行政区的设立及其制度；（十五）决定战争和和平的问题；（十六）应当由最高国家权力机关行使的其他职权。"
  addresses := (List.range 16).map (fun i => .sentence "1" 1 [i+1])
  rows := [[], [], []] ++ independentSelectionRows ++ List.replicate 7 [] }

def expectedRemoved : RemovalSelection := {
  source := editionFamily.source .amended2018 63 "1" "全国人民代表大会有权罢免下列人员：（一）中华人民共和国主席、副主席；（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；（三）中央军事委员会主席和中央军事委员会其他组成人员；（四）国家监察委员会主任；（五）最高人民法院院长；（六）最高人民检察院检察长。"
  actor := npcOrgId
  mode := .power
  action := .remove
  addresses := (List.range 6).map (fun i => .sentence "1" 1 [i+1])
  rows := independentRemovalEntries.map Prod.snd }

/-- Independent proof input from the reviewed source expectations, not a new
semantic reader. The complete source shape is checked separately. -/
def expectedSelection (i : Nat) : List (CnLaw.Semantics.Constitution.Personnel.Power) :=
  expectedSelected.rows[i]?.getD []

theorem selectionShape : expectedSelected.addresses.length = expectedSelected.rows.length := by decide

theorem selectionKeysData : List.range expectedSelected.addresses.length = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide

theorem selectionExpectedRows :
    (List.range expectedSelected.addresses.length).map expectedSelection = expectedSelected.rows := by decide

/-- Independent proof input from the reviewed source expectations, not a new
semantic reader. The complete source shape is checked separately. -/
def expectedRemoval (i : Nat) : List (CnLaw.Semantics.Constitution.Personnel.Power) :=
  expectedRemoved.rows[i]?.getD []

theorem removalShape : expectedRemoved.addresses.length = expectedRemoved.rows.length := by decide

theorem removalKeysData : List.range expectedRemoved.addresses.length = [0, 1, 2, 3, 4, 5] := by decide

theorem removalExpectedRows :
    (List.range expectedRemoved.addresses.length).map expectedRemoval = expectedRemoved.rows := by decide

/-- A bounded group of actual selected points. The same complete source
header is checked in every independent group; each requested point must
return its exact present row, including any explicitly empty row. This
proof input has no role in production selection. -/
def checkPointPlan {Plan Header Key Row : Type} [DecidableEq Header] [DecidableEq Row]
    (selected : Option Plan) (header : Plan → Header) (read : Plan → Key → Option Row)
    (keys : List Key) (expectedHeader : Header) (expected : Key → Row) : Bool :=
  match selected with
  | none => false
  | some plan => decide (header plan = expectedHeader) &&
      keys.all (fun key => decide (read plan key = some (expected key)))

/-- Interpret a finite certificate for an arbitrary plan and keys. The
existing complete-roster composition theorem will enforce full coverage;
this theorem establishes exactly the requested point equalities. -/
theorem checkPointPlan_sound {Plan Header Key Row : Type} [DecidableEq Header] [DecidableEq Row]
    (selected : Option Plan) (header : Plan → Header) (read : Plan → Key → Option Row)
    (keys : List Key) (expectedHeader : Header) (expected : Key → Row)
    (checked : checkPointPlan selected header read keys expectedHeader expected = true) :
    selected.map header = some expectedHeader ∧
      ∀ key ∈ keys, selected.bind (fun p => read p key) = some (expected key) := by
  cases selected with
  | none => cases checked
  | some plan =>
    have parts : (decide (header plan = expectedHeader) &&
        keys.all (fun key => decide (read plan key = some (expected key)))) = true := checked
    have both := Bool.and_eq_true_iff.mp parts
    refine ⟨congrArg some (of_decide_eq_true both.1), ?_⟩
    intro key member
    exact of_decide_eq_true (List.all_eq_true.mp both.2 key member)

/-- Divide the verified independent roster solely for bounded proof evaluation.
The choice of a midpoint has no bearing on legal position or meaning. -/
def selectionPrefixKeys : List Nat :=
  (List.range expectedSelected.addresses.length).take (expectedSelected.addresses.length / 2)

def selectionSuffixKeys : List Nat :=
  (List.range expectedSelected.addresses.length).drop (expectedSelected.addresses.length / 2)

theorem selectionKeys_complete :
    selectionPrefixKeys ++ selectionSuffixKeys = List.range expectedSelected.addresses.length :=
  List.take_append_drop _ _

private theorem selectionPrefixChecked :
    checkPointPlan (selectionPlanAt? .amended2018) RosterPlan.header RosterPlan.read
      selectionPrefixKeys expectedSelected.header expectedSelection = true := by decide +kernel

theorem selectionPrefixPoints :
    (selectionPlanAt? .amended2018).map RosterPlan.header = some expectedSelected.header ∧
      ∀ i ∈ selectionPrefixKeys,
        (selectionPlanAt? .amended2018).bind (fun p => p.read i) = some (expectedSelection i) :=
  checkPointPlan_sound (selectionPlanAt? .amended2018) RosterPlan.header RosterPlan.read
    selectionPrefixKeys expectedSelected.header expectedSelection selectionPrefixChecked

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
