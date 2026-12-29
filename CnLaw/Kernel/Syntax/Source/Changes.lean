import CnLaw.Kernel.Syntax.Static
import CnLaw.Kernel.Temporal.Edition.Ordinals

/-! A sentence changes only at its own structural cuts. Chronological
selection remains with Edition.WindowIndex. An ordinal is never a time. -/
namespace CnLaw.Syntax.Static

/-- Closed ordinals in the shared registered domain. -/
structure Interval where
  first : Nat
  last : Nat
  deriving DecidableEq

def Interval.contains (w : Interval) (atIndex : Nat) : Bool :=
  w.first ≤ atIndex && atIndex ≤ w.last

/-- Missing bound names deliberately produce an invalid interval. -/
def Interval.ofBounds {E : Type} (domain : Edition.EditionOrdinals E)
    (first last : Option E) : Interval :=
  ⟨(first.map domain.ordinal).getD 0, (last.map domain.ordinal).getD (domain.size - 1)⟩

structure TimedRow (Grammar Value : Type) where
  row : Row Grammar Value
  window : Option Interval := none
  labels : List (Interval × Grammar) := []
  requireLabel : Bool := false

variable {G V E : Type}

/-- Pop the original arity, suppress a whole inactive branch, and
recompute its direct arity from surviving children. The output stack
counts visible postorder rows in each original subtree. -/
def realize (plan : List (TimedRow G V)) (ordinal : Nat) :
    Except Failure (Program G V) := do
  let mut stack : List Nat := []
  let mut rows : List (Except Failure (Row G V)) := []
  for entry in plan do
    let n := match entry.row.shape with
      | .token _ => 0
      | .branch count => count
    let children := stack.take n
    if children.length != n || entry.row.shape == .branch 0 then throw .invalidTree
    let rest := stack.drop n
    let size := children.sum
    if !entry.window.all (·.contains ordinal) || (n > 0 && size == 0) then
      rows := rows.drop size
      stack := 0 :: rest
    else
      let grammar : Except Failure G := match entry.labels.filter (fun p => p.1.contains ordinal) with
        | [] => if entry.requireLabel then throw .missingEvidence else pure entry.row.grammar
        | [(_, g)] => pure g
        | _ => throw .conflict
      let shape := if n == 0 then entry.row.shape else .branch (children.countP (· != 0))
      rows := (grammar.map fun g => { entry.row with shape, grammar := g }) :: rows
      stack := (size + 1) :: rest
  let [size] := stack | throw .invalidTree
  if size == 0 then throw .absent
  -- Check labels only on rows surviving every ancestor window.
  rows.reverse.mapM id

/-- One delayed preparation per change boundary, even if the governing
instrument has thousands of unrelated amendments. -/
structure Changes (E G V : Type) where
  private mk ::
  domain : Edition.EditionOrdinals E
  private cuts : Std.TreeMap Nat (Thunk (Except Failure (Prepared G V)))

def Changes.size (changes : Changes E G V) : Nat := changes.cuts.size

private def prepareAt (plan : List (TimedRow G V)) (ordinal : Nat) :
    Except Failure (Prepared G V) := do
  let some tree := certify (← realize plan ordinal) | throw .invalidTree
  return tree

def changes (domain : Edition.EditionOrdinals E) (plan : List (TimedRow G V)) :
    Except Failure (Changes E G V) := do
  if domain.size == 0 then throw .missingEvidence
  if plan.isEmpty then throw .invalidTree
  let mut bounds : Std.TreeSet Nat := ({} : Std.TreeSet Nat).insert 0
  for entry in plan do
    for w in entry.window.toList ++ entry.labels.map Prod.fst do
      if w.last >= domain.size || w.first > w.last then throw .invalidTree
      bounds := bounds.insert w.first
      if w.last + 1 < domain.size then bounds := bounds.insert (w.last + 1)
  let mut cuts := ({} : Std.TreeMap Nat (Thunk (Except Failure (Prepared G V))))
  for bound in bounds.toList do
    cuts := cuts.insert bound (Thunk.mk fun _ => prepareAt plan bound)
  return ⟨domain, cuts⟩

def Changes.treeAt (changes : Changes E G V) (edition : E) : Except Failure (Prepared G V) := do
  let some ordinal := changes.domain.ordinal? edition | throw .missingEvidence
  let some (_, tree) := changes.cuts.getEntryLE? ordinal | throw .missingEvidence
  tree.get

/-- Structural audit forces every cut. Explicit absence is allowed here;
audit of the actual claimed coverage separately checks the registered sites. -/
def Changes.audit (changes : Changes E G V) : Except Failure Unit := do
  for (_, prepared) in changes.cuts.toList do
    match prepared.get with
    | .ok _ | .error .absent => pure ()
    | .error e => throw e

/-- The key table is built once. Looking up a sentence forces only its
own change index and the active structural segment. The attached position
is read independently on every edition, even when text is unchanged. -/
structure Entry (E G V : Type) where
  identity : ProvisionId
  plan : Thunk (Except Failure (Changes E G V))
  declared : E → Option Site

def register (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (entries : List (Entry E G V))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name) := fun _ _ _ => []) :
    Except Failure (Archive E G V) := do
  let mut table : Std.TreeMap String (Entry E G V) := {}
  for entry in entries do
    if entry.identity.key.isEmpty then throw .wrongSource
    if table.contains entry.identity.key then throw .conflict
    table := table.insert entry.identity.key entry
  return {
    reference, corpus, targets
    record := fun key edition => do
      let some entry := table[key.key]? | throw .absent
      let changes ← entry.plan.get
      let tree ← changes.treeAt edition
      let some site := entry.declared edition | throw .missingEvidence
      return ⟨site, tree⟩ }

end CnLaw.Syntax.Static
