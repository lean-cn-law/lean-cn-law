import CnLaw.Kernel.Normative.Conditions
import CnLaw.Kernel.Source.LawSource
import CnLaw.Kernel.Temporal.Edition.Ordinals

/-! Static declarations shared by the author command and selected-source
queries. This module does not interpret conditions or build a registry. -/
namespace CnLaw.Syntax.Static

/-- A branch consumes the immediately preceding complete subtrees.
Leaves carry the exact printed material, including punctuation. -/
inductive Shape where
  | token (text : String)
  | branch (arity : Nat)
  deriving DecidableEq

/-- Scope of the direct edge to the parent. A separate rule never supplies
a premise to its sibling. An exception blocks only its governing scope. -/
inductive Use where
  | premise | exception | independent
  deriving DecidableEq

structure Row (Grammar Value : Type) where
  shape : Shape
  grammar : Grammar
  names : List Lean.Name := []
  value : Option Value := none
  input : Option Lean.Name := none
  group : Option ConditionGrouping := none
  use : Use := .premise
  exports : List Lean.Name := []
  deriving DecidableEq

abbrev Program (Grammar Value : Type) := List (Row Grammar Value)

/-- Closed ordinals in the shared registered domain. -/
structure Interval where
  first : Nat
  last : Nat
  deriving DecidableEq

def Interval.intersect (w v : Interval) : Interval :=
  ⟨max w.first v.first, min w.last v.last⟩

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

/-- Sparse typed constructor provenance from the actual closed author expression.
The raw row and its model name identify the occurrence independently of edition
selection. The constructor is not a separate legal identity or fact. -/
structure ConstructorOrigin where
  rowIndex : Nat
  field : Lean.Name
  ctor : Lean.Name
  deriving DecidableEq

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
  constructorOrigins : List ConstructorOrigin := []

structure Article (E G V : Type) where
  instrument : String
  name : Lean.Name
  domain : Edition.EditionOrdinals E
  scope : Interval
  sentences : List (Sentence G V)
  /-- Namespace for declaration lookup only. Never used as legal identity. -/
  symbols : Lean.Name := .anonymous

/-- The same qualified logical path is used for a source owner and its
named descendants/terms. Printed numbering and effective time are separate. -/
def Article.logicalPath (a : Article E G V) (localName : Lean.Name) : Lean.Name :=
  a.name ++ localName

/-- One canonical logical path, with existing local and declaration-scope
spellings as lookup shorthands. Structural closure and the selected source
registry index exactly the same names. -/
def declarationNames (article symbols name : Lean.Name) : List Lean.Name :=
  let qualifiedName := if symbols.isAnonymous || symbols.isPrefixOf name then name else symbols ++ name
  [name,article ++ name,qualifiedName].eraseDups

/-- Apply ordinary enclosing namespace lookup to declarations only.
A registered legal identity always comes from the chosen entry. -/
def lookupScopedNameAt (scope name : Lean.Name)
    (existsAt : Lean.Name → Bool) : Lean.Name := Id.run do
  let mut ns := scope
  for _ in ns.components do
    let qualified := ns ++ name
    if existsAt qualified then return qualified
    ns := ns.getPrefix
  return name

/-- Stable logical owners, independent of the number of historical variants. -/
def Article.owners (a : Article E G V) : List Lean.Name :=
  (a.sentences.map (·.owner)).eraseDups

/-- Active declarations retain their original order for printed source matching. -/
def Article.activeSentences (a : Article E G V) (ordinal : Nat) : List (Sentence G V) :=
  if a.scope.contains ordinal then a.sentences.filter (·.scope.contains ordinal) else []

end CnLaw.Syntax.Static
