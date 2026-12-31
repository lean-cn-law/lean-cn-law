import Linglib.Syntax.Tree.Cat.Basic
import Linglib.Data.UD.DepRel.Basic

/-! The direct copular constituent layout, shared by static author syntax
and selected-tree predication. This geometry does not assert a legal norm. -/
namespace CnLaw.Syntax

inductive CopularLayoutFailure where
  | conflict | missingField | wrongSource

/-- A grammatical complement is not necessarily a class endpoint or a
legal conclusion. In particular an embedded clause keeps its own actor. -/
inductive CopularComplementKind where
  | nominal | clausal | verbal | adjectival
  deriving BEq

structure CopularLayout (α : Type u) where
  subject : Option α
  copula : α
  complement : α
  kind : CopularComplementKind
  modifiers : List α

private def copularComplementKind : Option PhraseStructure.Cat → Option CopularComplementKind
  | some (.lex .NOUN) | some (.lex .PROPN) | some (.lex .PRON) => some .nominal
  | some .S => some .clausal
  | some (.lex .VERB) => some .verbal
  | some (.lex .ADJ) => some .adjectival
  | _ => none

/-- A copula may be syntactically subjectless. Selection of a concrete
subject, including an inherited one, belongs to the enclosing scope. -/
def CopularLayout.subjectFor {α : Type u} (dependency : α → Option UD.DepRel)
    (parts : List α) : Except CopularLayoutFailure (Option α) :=
  match parts.filter (fun c => [some UD.DepRel.nsubj,some .csubj].contains (dependency c)) with
  | [] => .ok none
  | [subject] => .ok (some subject)
  | _ => .error .conflict

/-- Read direct constituents once. Missing or conflicting roles retain the
selected-tree failure categories; no identity or modality is inferred. -/
def CopularLayout.fromChildren {α : Type u} (category : α → Option PhraseStructure.Cat)
    (dependency : α → Option UD.DepRel) (adjunct terminal : α → Bool)
    (same : α → α → Bool) (parts : List α) (extended : Bool := false) :
    Except CopularLayoutFailure (CopularLayout α) := do
  let subject ← CopularLayout.subjectFor dependency parts
  let [copula] := parts.filter (fun c => dependency c == some .cop) | throw .missingField
  unless terminal copula && !adjunct copula && category copula == some (.lex .AUX) do
    throw .wrongSource
  let candidates := parts.filterMap fun c => do
    guard ((dependency c).isNone && !adjunct c)
    let kind ← copularComplementKind (category c)
    guard ((extended || kind == .nominal) && (kind != .clausal || !terminal c))
    return (c,kind)
  let [(complement,kind)] := candidates | throw .wrongSource
  let modifiers := parts.filter fun c => !(same c complement || same c copula ||
    subject.any (same c) || category c == some (.lex .PUNCT))
  -- Only an actual, locally marked modifier can stay outside the unique
  -- complement. A clause-final discourse particle must actually follow it.
  let after := (parts.dropWhile fun c => !same c complement).drop 1
  unless modifiers.all (fun c => extended && (
      (dependency c == some .advmod && category c == some (.lex .ADV)) ||
      (kind != .clausal && dependency c == some .obl &&
        [some (.lex .ADP),some (.lex .NOUN),some (.lex .PROPN),some (.lex .PRON)].contains (category c)) ||
      (dependency c == some .discourse && category c == some (.lex .PART) &&
        terminal c && !adjunct c && after.any (same c)))) do throw .wrongSource
  return ⟨subject,copula,complement,kind,modifiers⟩

end CnLaw.Syntax
