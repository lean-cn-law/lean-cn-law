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

def changes (domain : Edition.EditionOrdinals E) (plan : List (TimedRow G V))
    (scope : Option Interval := none) :
    Except Failure (Changes E G V) := do
  if domain.size == 0 then throw .missingEvidence
  if plan.isEmpty then throw .invalidTree
  let mut bounds : Std.TreeSet Nat := ({} : Std.TreeSet Nat).insert 0
  if let some window := scope then
    if window.last >= domain.size || window.first > window.last then throw .invalidTree
    bounds := bounds.insert window.first
    if window.last + 1 < domain.size then bounds := bounds.insert (window.last + 1)
  for entry in plan do
    for w in entry.window.toList ++ entry.labels.map Prod.fst do
      if w.last >= domain.size || w.first > w.last then throw .invalidTree
      bounds := bounds.insert w.first
      if w.last + 1 < domain.size then bounds := bounds.insert (w.last + 1)
  let mut cuts := ({} : Std.TreeMap Nat (Thunk (Except Failure (Prepared G V))))
  for bound in bounds.toList do
    if scope.all (·.contains bound) then
      cuts := cuts.insert bound (Thunk.mk fun _ => prepareAt plan bound)
    else
      cuts := cuts.insert bound (Thunk.mk fun _ => .error .absent)
  return ⟨domain, cuts⟩

/-- The cut identifier is local to this sentence plan, never a legal edition. -/
def Changes.segmentAt (changes : Changes E G V) (edition : E) : Except Failure (Nat × Prepared G V) := do
  let some ordinal := changes.domain.ordinal? edition | throw .missingEvidence
  let some (first, tree) := changes.cuts.getEntryLE? ordinal | throw .missingEvidence
  return (first, ← tree.get)

def Changes.treeAt (changes : Changes E G V) (edition : E) : Except Failure (Prepared G V) :=
  (changes.segmentAt edition).map Prod.snd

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
  declared : E → Except Failure Site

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
      let site ← entry.declared edition
      let changes ← entry.plan.get
      let tree ← changes.treeAt edition
      return ⟨site, tree⟩ }

/-- Printed numbering and paragraph paths change independently. -/
structure Sentence (G V : Type) where
  owner : Lean.Name
  numbers : List (Interval × ArticleId)
  addresses : List (Interval × LawSource.ArticlePosition)
  scope : Interval
  inserted : Bool
  rows : List (TimedRow G V)
  conclusion : Option String := none
  scopeNote : Option String := none

structure Article (E G V : Type) where
  instrument : String
  name : Lean.Name
  domain : Edition.EditionOrdinals E
  scope : Interval
  sentences : List (Sentence G V)
  /-- Namespace for declaration lookup only. Never used as legal identity. -/
  symbols : Lean.Name := .anonymous

/-- Legal keys use the printed source symbol, never the Lean namespace.
Simple identifiers need no pretty-printer or escaping. Keeping this case
transparent also lets the kernel check closed source witnesses. -/
private def sourceSymbol (n : Lean.Name) : String :=
  match n with
  | .str .anonymous s =>
    let cs := s.toList
    if cs.head?.any (·.isAlpha) && cs.all (fun c => c.isAlphanum || c == '_')
    then s else n.toString
  | _ => n.toString

def Article.key (a : Article E G V) (owner : Lean.Name) : ProvisionId :=
  let localId := sourceSymbol a.name
  ⟨s!"{a.instrument.length}:{a.instrument}{localId.length}:{localId}{sourceSymbol owner}"⟩

/-- Select a named historical edition without making an assertion of
effect at a time. The archive must still identify and verify its source. -/
def Archive.atEdition (db : Archive E G V) (key : ProvisionId) (edition : E) :
    Except Failure (Selected db key) := do
  let some ref := db.reference edition | throw .missingEvidence
  select db key (.unique edition ref)

private def choose {α : Type} (values : List (Interval × α)) (i : Nat) : Except Failure α :=
  match values.filter (·.1.contains i) with
  | [] => .error .absent
  | [(_, x)] => .ok x
  | _ => .error .conflict

/-- Audit the tree only within its declared life. Earlier editions of
the same instrument need not assign item numbers to a future sentence. -/
def Article.plan (a : Article E G V) (s : Sentence G V) : Except Failure (Changes E G V) := do
  if a.scope.last >= a.domain.size || s.scope.last >= a.domain.size then throw .invalidTree
  changes a.domain s.rows (some ⟨max a.scope.first s.scope.first, min a.scope.last s.scope.last⟩)

/-- The independent position witness is keyed by stable sentence and
edition. Neither the text nor the source digest comes from the tree. -/
def Article.entries (a : Article E G V) (pin : ProvisionId → E → Option Site) :
    Except Failure (List (Entry E G V)) := do
  let valid := fun (w : Interval) => w.first ≤ w.last && w.last < a.domain.size
  -- Same predicate as trimAscii, without constructing a dependent slice.
  if a.instrument.toList.all Char.isWhitespace || a.name.isAnonymous then throw .wrongSource
  if !valid a.scope || a.sentences.isEmpty then throw .invalidTree
  let mut entries : List (Entry E G V) := []
  for s in a.sentences do
    if !valid s.scope || s.numbers.isEmpty || s.addresses.isEmpty ||
        !s.numbers.all (valid ·.1) || !s.addresses.all (valid ·.1) then throw .invalidTree
    let key := a.key s.owner
    let declared : E → Except Failure Site := fun (e : E) => do
      let some i := a.domain.ordinal? e | throw Failure.missingEvidence
      if !(a.scope.contains i && s.scope.contains i) then throw Failure.absent
      let number ← choose s.numbers i
      let path ← choose s.addresses i
      let some site := pin key e | throw Failure.missingEvidence
      if site.source.provision.law != .registered a.instrument then throw Failure.wrongSource
      if site.position.article != number || site.address != path then throw Failure.wrongSource
      pure site
    entries := ⟨key, Thunk.mk fun _ => a.plan s, declared⟩ :: entries
  return entries.reverse

end CnLaw.Syntax.Static
