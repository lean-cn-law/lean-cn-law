import Linglib.Syntax.Tree.Cat.Basic
import Linglib.Data.UD.DepRel.Basic

/-! The direct copular constituent layout, shared by static author syntax
and selected-tree predication. This geometry does not assert a legal norm. -/
namespace CnLaw.Syntax

inductive CopularLayoutFailure where
  | conflict | missingField | wrongSource

structure CopularLayout (α : Type u) where
  subject : Option α
  copula : α
  nominal : α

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
    (same : α → α → Bool) (parts : List α) :
    Except CopularLayoutFailure (CopularLayout α) := do
  let subject ← CopularLayout.subjectFor dependency parts
  let [copula] := parts.filter (fun c => dependency c == some .cop) | throw .missingField
  unless terminal copula && !adjunct copula && category copula == some (.lex .AUX) do
    throw .wrongSource
  let [nominal] := parts.filter (fun c =>
    [some (.lex .NOUN),some (.lex .PROPN),some (.lex .PRON)].contains (category c) &&
      (dependency c).isNone && !adjunct c) | throw .wrongSource
  unless parts.all (fun c => same c nominal || same c copula ||
      subject.any (same c) || category c == some (.lex .PUNCT)) do throw .wrongSource
  return ⟨subject,copula,nominal⟩

end CnLaw.Syntax
