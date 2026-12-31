import CnLaw.Kernel.Temporal.Edition.Index
import CnLaw.Kernel.Syntax.Source.ScopeIndex
import CnLaw.Kernel.Syntax.Source.ScopedRows.Proofs
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.SentenceAddress
import CnLaw.Kernel.Temporal.Clock.Proofs
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Reference.Selected

namespace ClockPrecisionFixture
open CnLaw CnLaw.Edition CnLaw.TemporalValidity

edition_keys Edition for "intraday-fixture" where
  | original => "initial-publication"
  | morning => "amendment-one"
  | afternoon => "amendment-two"
  | next => "later-amendment"

private def family : Family Edition where
  instrument := "intraday-fixture"
  registered := Family.namedRows "intraday-fixture" "Synthetic clocked law" Edition.registeredKeys
  nonempty := by decide
  sameInstrument := by decide
  uniqueKeys := by decide
  uniqueValues := by decide

-- Explicit legal coordinate: synthetic UTC+08 timeline, ticks are seconds
-- within this legal day. Names are stable references, not date encodings.
private abbrev Boundary := LegalBoundary "UTC+08 synthetic seconds"
private abbrev clock := BoundaryClock.legal "UTC+08 synthetic seconds"
private def catalog : List (CatalogRow "intraday-fixture" Boundary) :=
  [⟨Edition.original, some (.date 20260101)⟩,
   ⟨Edition.morning, some (.timed 20260102 32400 .hour)⟩,
   ⟨Edition.afternoon, some (.timed 20260102 55800 .minute)⟩,
   ⟨Edition.next, some (.date 20260103)⟩]
private def windows := (CatalogRow.compileSuccessive catalog).get (by decide)
private def idx := family.windowIndexOn clock windows [Edition.original,Edition.morning,Edition.afternoon,Edition.next]

#guard (idx.activeAt (.timed 20260102 32399 .second)).map Prod.fst == [Edition.original]
#guard (idx.activeAt (.timed 20260102 32400 .second)).map Prod.fst == [Edition.morning]
#guard (idx.activeAt (.timed 20260102 55799 .second)).map Prod.fst == [Edition.morning]
#guard (idx.activeAt (.timed 20260102 55800 .second)).map Prod.fst == [Edition.afternoon]
#guard (idx.activeAt (.timed 20260103 0 .second)).map Prod.fst == [Edition.next]
#guard idx.selectionAtLegalDay 20260102 == .incompleteEvidence
#guard (idx.selectionAtLegalDay 20260103) == .unique Edition.next ⟨"intraday-fixture", "later-amendment"⟩
#guard (windows.head?.map (·.window.begins)) == some (.date 20260101)
#guard (idx.queryAtInstant? (fun (_ : Unit) => none) some ()).isNone
#guard (idx.queryAtInstant? (fun (_ : Unit) => some (.date 20260102)) some ()).isNone
#guard idx.queryAtInstant? (fun (_ : Unit) => some (.timed 20260102 55800 .second)) some () == some Edition.afternoon

-- Same moment with different sourced precision is not a successive date.
#guard (CatalogRow.compileSuccessive
  [⟨Edition.morning, some (.timed 20260102 32400 .hour : Boundary)⟩,
   ⟨Edition.afternoon, some (.timed 20260102 32400 .minute)⟩]).isNone

-- Independent source records can corroborate the same instant with different
-- precision. The actual shared retained window and point index must agree.
private def oldRecorded : ProvisionWindow Boundary :=
  ⟨.corpus "independent-old-end", .date 20260101,
    some (.timed 20260102 32400 .minute, .superseded)⟩
private def newRecorded : ProvisionWindow Boundary :=
  ⟨.corpus "independent-new-start", .timed 20260102 32400 .second, none⟩
private def independent (old new : ProvisionWindow Boundary) :=
  family.prepareWindowLookup clock
    [⟨Edition.original, old, "independent predecessor end"⟩,
     ⟨Edition.morning, new, "independent successor start"⟩]
private def independentPair := independent oldRecorded newRecorded
private def independentEditions := [Edition.original, Edition.morning]
private def independentIndex := independentPair.windowIndex independentEditions
#guard independentIndex.queryAt? some (.timed 20260102 32399 .second) == some Edition.original
#guard independentIndex.queryAt? some (.timed 20260102 32400 .second) == some Edition.morning
#guard independentIndex.selectionAtLegalDay 20260102 == .incompleteEvidence
#guard (independentPair.retainedWindow? independentEditions).any
  (fun w => w.begins == oldRecorded.begins && w.ending == newRecorded.ending)
#guard (independentPair.resolve Edition.original).any (fun (_,w) => w.ending == oldRecorded.ending)
#guard (independentPair.resolve Edition.morning).any (fun (_,w) => w.begins == newRecorded.begins)
#guard oldRecorded.ending.map Prod.fst != some newRecorded.begins
#guard ((independent oldRecorded {newRecorded with begins := .timed 20260102 32401 .second}).retainedWindow?
  independentEditions).isNone
#guard ((independent {oldRecorded with ending := some (.timed 20260102 32400 .minute, .repealed)} newRecorded).retainedWindow?
  independentEditions).isNone
#guard ((independent {oldRecorded with ending := some (.date 20260102, .superseded)} newRecorded).retainedWindow?
  independentEditions).isNone

-- With an unknown successor, do not extend the predecessor across the gap.
private def incompleteCatalog : List (CatalogRow "intraday-fixture" Boundary) :=
  [⟨Edition.original, some (.date 20260101)⟩, ⟨Edition.morning, none⟩,
   ⟨Edition.afternoon, some (.timed 20260102 55800 .minute)⟩, ⟨Edition.next, some (.date 20260103)⟩]
private def gap := family.windowIndexOn clock
  ((CatalogRow.compileSuccessive incompleteCatalog).get (by decide)) [Edition.original,Edition.morning,Edition.afternoon,Edition.next]
#guard gap.selectionAt (.timed 20260102 32400 .hour) == .incompleteEvidence
#guard (gap.activeAt (.timed 20260102 55800 .second)).map Prod.fst == [Edition.afternoon]

-- The same actual retained source reader, version ranges and scope accept the
-- typed intraday catalog, not a parallel date-vs-time tree interpreter.
open CnLaw.Syntax CnLaw.LegalModel
private def defaults : ArticleDefaults Edition Boundary := ⟨family, windows, []⟩
private def allEditions := [Edition.original, Edition.morning, Edition.afternoon, Edition.next]
private def prepared := defaults.preparedWindows
private def scope := QueryScope.from prepared allEditions
private def domain := RetainedEditionDomain.checked prepared allEditions
private def token (role : UD.DepRel) : RetainedNode Edition ReviewTypeBinding :=
  RetainedNode.fixed ((ClauseTree.writtenToken .NOUN "乙").withDependency role)
private def native : RetainedNode Edition ReviewTypeBinding :=
  RetainedNode.phrase .sentence "synthetic intraday clause" [
    RetainedNode.within domain none (some Edition.morning) (token .obj),
    RetainedNode.within domain (some Edition.afternoon) none (token .obl)]
private def source := RetainedSource.fromDeclaredTree prepared
  (fun _ => some (ArticleId.ordinary 1, "1")) native
  { conclusion := "synthetic role", scopeNote := "fixture only",
    evaluate := fun _ tree => some (tree.subtrees.any (fun node => node.value.cat.dependency == some .obj)) }
private def scopedIndex := prepared.windowIndex allEditions
private def read := RetainedSource.declaredQueryAt? `intraday scope source

#guard (prepared.retainedWindow? allEditions).isSome
#guard prepared.recordedFrom Edition.morning == [Edition.morning, Edition.afternoon, Edition.next]
#guard (scopedIndex.queryAt? read (.timed 20260102 55799 .second)).any (·.value.expected)
#guard (scopedIndex.queryAt? read (.timed 20260102 55800 .second)).any (!·.value.expected)
#guard (scopedIndex.queryAt? read (.timed 20260102 55799 .second)).map (·.reading.source.provision.edition) == some "amendment-one"
#guard (scopedIndex.queryAt? read (.timed 20260102 55800 .second)).map (·.reading.source.provision.edition) == some "amendment-two"
#guard scopedIndex.selectionAtLegalDay 20260102 == .incompleteEvidence
#guard (prepared.recordedWindows allEditions).length == 4

end ClockPrecisionFixture


namespace AuthoredClockPrecision
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Edition CnLaw.TemporalValidity CnLaw.LegalModel CnLaw.Objects

edition_family for registered "authored-intraday" titled "Synthetic authored law"
  time_basis "UTC+08 synthetic seconds" where
  enacted ("initial", 20260101)
  amended ("morning", 20260102 at 9) ("afternoon", 20260102 at 15:30)
  amended ("later", 20260102 at 15:30:01)

formalized_article timed retained_from .enactedinitial where
  | S fixed source 1 "1"
    | NOUN "事项" export_term itemWord =>
        model marker : ObjectId := ⟨"item"⟩ => { explanation := "固定词项。", value := .term marker }
    | PUNCT "。"
  | S changed source 1 "2"
    | NOUN as items
      | NOUN "原事项" =>
          model base : CnLaw.Objects.ObjectId := ⟨"base"⟩ => { explanation := "始终保留。", value := .term base }
      | NOUN "上午事项" .conj retained_from .amendedmorning through .amendedmorning =>
          model morning : CnLaw.Objects.ObjectId := ⟨"morning"⟩ => { explanation := "上午有效。" }
      | NOUN "下午事项" .conj retained_from .amendedafternoon through .amendedafternoon =>
          model afternoon : CnLaw.Objects.ObjectId := ⟨"afternoon"⟩ => { explanation := "下午有效。" }
    | PUNCT "。"
  | S interval.item source 1 "3" retained_from .enactedinitial through .amendedmorning
    | NOUN "旧事项" export_term itemWord => model marker : ObjectId := ⟨"old-item"⟩
    | PUNCT "。"
  | S interval.item source 1 "3" retained_from .amendedafternoon through .amendedafternoon
    | NOUN "新事项" export_term itemWord => model marker : ObjectId := ⟨"new-item"⟩
    | PUNCT "。"


private abbrev Boundary := LegalBoundary "UTC+08 synthetic seconds"
private def sharedIndex := articlePreparedWindows.windowIndex articleOrdinals.editions

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (para,words) ← if id == timed.key `fixed then some ("1","事项。")
    else if id == timed.key `changed then
      some ("2",if e == .amendedmorning then "原事项上午事项。"
        else if e == .amendedafternoon then "原事项下午事项。" else "原事项。")
    else if id == timed.key `interval.item then
      if e == .amendedlater then none
      else some ("3",if e == .amendedafternoon then "新事项。" else "旧事项。")
    else none
  return ⟨id,⟨"fixture","authored-clock-digest",1,[← para.toNat?]⟩,.paragraph para,
    LawSource.SourceText.inEdition ref 1 para words⟩

private def archive : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [timed]).toOption

private def fixedAt (point : Boundary) : Option LawSource.SourceText := do
  let db ← archive
  let selected ← (selectAt db (timed.key `fixed) sharedIndex point).toOption
  let actual ← (selected.term `fixed.itemWord).toOption
  guard (actual.spelling == "事项" && actual.origin.identity == some ⟨"item"⟩)
  return selected.record.site.source

private def changedAt (point : Boundary) : Option (List ObjectId) := do
  let db ← archive
  let selected ← (selectAt db (timed.key `changed) sharedIndex point).toOption
  let group ← (query selected `changed.items).toOption
  let members ← group.cursor.nominalSelections.toOption
  members.mapM (fun member => member.head.objectId.toOption)

#guard (fixedAt (.timed 20260102 32400 .second)).map (·.provision.edition) == some "morning"
#guard (fixedAt (.timed 20260102 55800 .second)).map (·.provision.edition) == some "afternoon"
#guard (fixedAt (.timed 20260102 55801 .second)).map (·.provision.edition) == some "later"
#guard (fixedAt (.date 20260102)).isNone
#guard (changedAt (.date 20260102)).isNone
#guard changedAt (.timed 20260102 32400 .second) == some [⟨"base"⟩,⟨"morning"⟩]
#guard changedAt (.timed 20260102 55800 .second) == some [⟨"base"⟩,⟨"afternoon"⟩]
#guard changedAt (.timed 20260102 55801 .second) == some [⟨"base"⟩]

-- The same hierarchical logical key selects different exact source terms
-- at legal second boundaries; a day-only observation or retired owner
-- cannot resolve a term just because the spelling was registered before.
private def variantAt (point : Boundary) : Option (String × ObjectId) := do
  let db ← archive
  let selected ← (selectAt db (timed.key `interval.item) sharedIndex point).toOption
  let term ← (selected.term `interval.item.itemWord).toOption
  let id ← term.origin.objectId.toOption
  return (selected.record.site.source.provision.edition,id)

#guard variantAt (.timed 20260102 55799 .second) == some ("morning",⟨"old-item"⟩)
#guard variantAt (.timed 20260102 55800 .second) == some ("afternoon",⟨"new-item"⟩)
#guard (variantAt (.timed 20260102 55801 .second)).isNone
#guard (variantAt (.date 20260102)).isNone

private def caseClock : EditionClock (TemporalValidity.Day × Nat) where
  legalDay := Prod.fst
  boundaryAt? := fun basis point =>
    if basis == "UTC+08 synthetic seconds" then some (.timed point.1 point.2 .second) else none

#guard (show Option Bool from do
  let source ← fixedAt (.timed 20260102 32400 .second)
  let [(name,some window)] := articlePreparedWindows.recordedWindows [Edition.amendedmorning] | none
  guard (name == source.provision.edition)
  return window.statusAt? caseClock (20260102,55799) == some .inForce &&
    window.statusAt? caseClock (20260102,55800) != some .inForce &&
    window.statusAt? dateClock 20260102 != some .inForce).getD false

-- Discovery is explicit and uses the same registered source and windows.
private def termEntries : Option (List Terminology.Entry) := do
  let db ← archive
  (timed.discoverTerms db articlePreparedWindows).toOption

#guard termEntries.any fun entries => entries.any fun e => e.recordedWindows.any fun (name,w) =>
  name == "afternoon" && w.any (fun window =>
    window.basis == "UTC+08 synthetic seconds" && window.value.begins.position == some 55800)
#guard termEntries.any (fun entries => (Terminology.toJson entries).compress.contains "timeBasis")
#guard termEntries.any (fun entries => (Terminology.toJson entries).compress.contains "55800")

-- Both point queries must use the exact same precomputed instrument index.
open Lean in
run_cmd do
  let some fixedCode := (← getConstInfo ``fixedAt).value? | throwError "missing fixed point reader"
  let some changedCode := (← getConstInfo ``changedAt).value? | throwError "missing changed point reader"
  unless (fixedCode.find? (·.isConstOf ``sharedIndex)).isSome do
    throwError "fixed point reader must consume shared instrument index"
  unless (changedCode.find? (·.isConstOf ``sharedIndex)).isSome do
    throwError "changed point reader must consume shared instrument index"

end AuthoredClockPrecision

namespace PendingClockPrecision
open CnLaw CnLaw.Edition
edition_family for pending "pending-intraday" titled "Synthetic pending law"
  time_basis "UTC+08 synthetic seconds" where
  enacted ("initial", 20260101)
  amended ("next", 20260102 at 14:30)
#guard (editionFamily.rows[1]?.bind (·.commencement)).any (fun p => p.position == some 52200)
#guard (editionFamily.source Edition.amendednext (.ordinary 1) "1" "合成原文").provision.law ==
  .pending "pending-intraday" "Synthetic pending law"
end PendingClockPrecision

namespace InvalidAuthoredClock
/-- error: subday commencement requires an explicit legal time_basis -/
#guard_msgs in
edition_family for registered "missing-basis" titled "Synthetic" where
  enacted ("v1", 20260102 at 9)
/-- error: invalid commencement clock; use an independently evidenced normalized tick when needed -/
#guard_msgs in
edition_family for registered "invalid-minute" titled "Synthetic" time_basis "clock" where
  enacted ("v1", 20260102 at 9:60)
end InvalidAuthoredClock


namespace SourceScopeSweepFixture
open CnLaw.Syntax.Static

-- One thousand genuine source changes in a much larger ordinal domain:
-- the implementation constructs cuts, not one record per edition.
private def amendmentRows : List (Interval × Nat) :=
  (List.range 1000).map fun i => (⟨i * 1000, i * 1000 + 499⟩,i)

private def sparseAmendments : Bool := Id.run do
  let some index := SourceScopeIndex.prepare 1000000 amendmentRows | return false
  return index.boundaryCount == 2000 &&
    (List.range 1000).all (fun i =>
      index.activeAt (i * 1000) == some [i] &&
      index.activeAt (i * 1000 + 499) == some [i] &&
      index.activeAt (i * 1000 + 500) == some [] &&
      index.activeAt (i * 1000 + 999) == some [] &&
      (index.runAt (i * 1000 + 250)).any (fun run =>
        run.scope.first == i * 1000 && run.scope.last == i * 1000 + 499 && run.active == [i]) &&
      (index.runAt (i * 1000 + 750)).any (fun run =>
        run.scope.first == i * 1000 + 500 && run.scope.last == i * 1000 + 999 && run.active.isEmpty)) &&
    (index.activeAt 1000000).isNone

#guard sparseAmendments

-- Actual overlap, ordered duplicate values, equal start/end cuts,
-- out-of-domain and invalid windows must not be collapsed to a winner.
private def overlapRows : List (Interval × Nat) :=
  [(⟨4,9⟩,7),(⟨0,4⟩,9),(⟨4,4⟩,7),(⟨5,5⟩,8)]

#guard (do
  let index ← SourceScopeIndex.prepare 10 overlapRows
  return (List.range 10).all fun i =>
    index.activeAt i == some ((overlapRows.filter (fun row => row.1.contains i)).map Prod.snd)) == some true
#guard (SourceScopeIndex.prepare 10 ([(⟨7,6⟩,1)] : List (Interval × Nat))).isNone
#guard (SourceScopeIndex.prepare 10 ([(⟨0,10⟩,1)] : List (Interval × Nat))).isNone

end SourceScopeSweepFixture

namespace ScopedRosterFixture
open CnLaw.Syntax.Static CnLaw.Edition
private structure ExampleRow where
  domain : EditionOrdinals Nat
  window : Interval
  value : Nat
private def ascending := EditionOrdinals.from ([3,7,9] : List Nat)
private def descending := EditionOrdinals.from ([9,7,3] : List Nat)
private def values (rows : List ExampleRow) (edition : Nat) : List Nat :=
  ((prepareScopedRows rows ExampleRow.domain ExampleRow.window).read edition).map ExampleRow.value
private def uniform : List ExampleRow :=
  [⟨ascending,⟨1,2⟩,7⟩,⟨ascending,⟨0,1⟩,9⟩,⟨ascending,⟨1,1⟩,7⟩]
#guard values uniform 3 == [9]
#guard values uniform 7 == [7,9,7]
#guard values uniform 9 == [7]
#guard values uniform 5 == []
private def mixed : List ExampleRow :=
  [⟨ascending,⟨0,0⟩,1⟩,⟨descending,⟨0,0⟩,2⟩,⟨ascending,⟨0,1⟩,3⟩]
#guard values mixed 3 == [1,3]
#guard values mixed 9 == [2]
#guard values mixed 7 == [3]
#guard values mixed 0 == []
#guard values [⟨ascending,⟨1,0⟩,1⟩,⟨ascending,⟨0,9⟩,2⟩] 9 == [2]
private def table : Std.TreeMap Nat (List ExampleRow) := (∅ : Std.TreeMap Nat (List ExampleRow))
  |>.insert 10 uniform |>.insert 20 mixed
private def read := prepareScopedTable table ExampleRow.domain ExampleRow.window
#guard (read.read 10 7).map ExampleRow.value == [7,9,7]
#guard (read.read 20 9).map ExampleRow.value == [2]
#guard (read.read 0 7).isEmpty

end ScopedRosterFixture
