import CnLaw.Kernel.Temporal.Edition.Index
import Std.Data.TreeMap.Lemmas

namespace CnLaw.Edition

private theorem classifyRows_of_many (incomplete : Bool) (rows : List (α × Reference))
    (many : 1 < rows.length) : WindowLookup.classifyActiveReferences incomplete rows = .conflictingVersions := by
  cases rows with
  | nil => simp at many
  | cons row tail =>
    cases tail with
    | nil => simp at many
    | cons row' tail => rfl

theorem WindowLookup.classifyActiveSet_eq_references (incomplete : Bool) (active : Std.TreeMap Nat (α × Reference)) :
    WindowLookup.classifyActiveSet incomplete active = WindowLookup.classifyActiveReferences incomplete (active.toList.map Prod.snd) := by
  unfold WindowLookup.classifyActiveSet
  split
  next many =>
    symm
    apply classifyRows_of_many
    simpa [Std.TreeMap.length_toList] using many
  next _ => rfl

/-- Point selection is exactly the exhaustive active-reference classification.
The size shortcut cannot turn a conflict into a unique operative version. -/
theorem WindowIndex.selectionAt_eq_activeAt [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (index : WindowIndex α Time) (point : Time) :
    index.selectionAt point = WindowLookup.classifyActiveReferences index.incomplete (index.activeAt point) :=
  WindowLookup.classifyActiveSet_eq_references _ _

theorem WindowIndex.queryAtM_unique [Monad m] [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (index : WindowIndex α Time) (query : α → m (Option β)) (point : Time) (edition : α) ref
    (selected : index.selectionAt point = .unique edition ref) : index.queryAtM query point = query edition := by
  simp [queryAtM, selected, WindowLookup.readM]

theorem WindowIndex.queryAtM_unresolved [Monad m] [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (index : WindowIndex α Time) (query : α → m (Option β)) (point : Time)
    (unresolved : ∀ e ref, index.selectionAt point ≠ .unique e ref) :
    index.queryAtM query point = pure none := by
  unfold queryAtM WindowLookup.readM
  cases selected : index.selectionAt point with
  | unique e ref => exact False.elim (unresolved e ref selected)
  | _ => rfl

end CnLaw.Edition
