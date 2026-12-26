import CnLaw.Kernel.Temporal.Edition.Index
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Source.Article
import CnLaw.Kernel.Temporal.Clock.Proofs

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
