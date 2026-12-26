import CnLaw.Kernel.Temporal.Edition
import Std.Data.HashMap.Basic

namespace CnLaw.Edition

/-- Group by exact typed identity, retaining all records and their order. -/
def groupedRows [DecidableEq α] [Hashable α] (key : β → α) (rows : List β) : Std.HashMap α (List β) :=
  rows.foldr (fun row acc => acc.insert (key row) (row :: acc.getD (key row) [])) ∅

/-! The immutable prepared lookup stores actual maps, rather than a function
that rebuilds them whenever an edition is requested. -/
structure PreparedWindowLookup (α Time : Type) [DecidableEq α] [Hashable α] where
  instrument : String
  clock : TemporalValidity.BoundaryClock Time
  registered : Std.HashMap α (List (α × NamedReference))
  pinned : Std.HashMap α (List (α × PinnedVersion))
  witnesses : Std.HashMap α (List (WindowEvidence α Time))

def Family.prepareWindowLookup [DecidableEq α] [Hashable α] (family : Family α)
    (clock : TemporalValidity.BoundaryClock Time) (evidence : List (WindowEvidence α Time)) :
    PreparedWindowLookup α Time :=
  ⟨family.instrument, clock, groupedRows Prod.fst family.registered,
    groupedRows Prod.fst family.pinnedVersions, groupedRows WindowEvidence.edition evidence⟩

def PreparedWindowLookup.resolve [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (edition : α) : Option (Reference × TemporalValidity.ProvisionWindow Time) := do
  let [entry] := lookup.registered.getD edition [] | none
  let ref := entry.2.reference
  let p := (resolvePinnedText lookup.instrument ref (lookup.pinned.getD edition [])).map Version.validityWindow
  let w ← resolveWindowEvidence lookup.clock p (lookup.witnesses.getD edition [])
  return (ref, w)
end CnLaw.Edition
