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
  let candidates : List (α × CopularComplementKind) := parts.filterMap fun (c : α) =>
    if (dependency c).isNone && !adjunct c then
      match copularComplementKind (category c) with
      | some kind =>
        if (extended || kind == CopularComplementKind.nominal) &&
            (kind != CopularComplementKind.clausal || !terminal c) then some (c,kind) else none
      | none => none
    else none
  let [candidate] := candidates | throw CopularLayoutFailure.wrongSource
  let complement : α := candidate.1
  let kind : CopularComplementKind := candidate.2
  let modifiers : List α := parts.filter fun (c : α) => !(same c complement || same c copula ||
    subject.any (same c) || category c == some (PhraseStructure.Cat.lex UD.UPOS.PUNCT))
  -- Only an actual, locally marked modifier can stay outside the unique
  -- complement. A clause-final discourse particle must actually follow it.
  let beforeCopula : List α := parts.takeWhile fun c => !same c copula
  let after : List α := (parts.dropWhile fun c => !same c complement).drop 1
  unless modifiers.all (fun (c : α) => extended && (
      (dependency c == some UD.DepRel.advmod && category c == some (PhraseStructure.Cat.lex UD.UPOS.ADV)) ||
      -- A preposed clause-level oblique qualifies the copular assertion,
      -- not the embedded clause's actor or event. A trailing oblique of
      -- a clausal complement is not silently assigned to the outer clause.
      ((kind != CopularComplementKind.clausal || beforeCopula.any (same c)) &&
        dependency c == some UD.DepRel.obl &&
        ([some (PhraseStructure.Cat.lex UD.UPOS.ADP),some (PhraseStructure.Cat.lex UD.UPOS.NOUN),
          some (PhraseStructure.Cat.lex UD.UPOS.PROPN),some (PhraseStructure.Cat.lex UD.UPOS.PRON)] : List (Option PhraseStructure.Cat)).contains (category c)) ||
      (dependency c == some UD.DepRel.discourse && category c == some (PhraseStructure.Cat.lex UD.UPOS.PART) &&
        terminal c && !adjunct c && after.any (same c)))) do throw CopularLayoutFailure.wrongSource
  return ⟨subject,copula,complement,kind,modifiers⟩

end CnLaw.Syntax
