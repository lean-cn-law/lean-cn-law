import Linglib.Syntax.Tree.Cat.Basic
import Linglib.Data.UD.DepRel.Basic

namespace CnLaw.Syntax

/-- One actual adpositional head and its immediate grammatical
complement. The nominal and clausal readings share this selection. An
extra core argument or unmarked nominal cannot supply the complement. -/
structure AdpositionalProjection where
  headIndex : Nat
  complementIndex : Nat

/-- The typed source tree and its checked printed review tree use the
same immediate grammatical head/complement geometry. Neither the text nor
a legal payload participates in this selection. -/
def AdpositionalProjection.fromCategories? {Category : Type u}
    (linguistic : Category → Option PhraseStructure.Cat)
    (dependency : Category → Option UD.DepRel) (host : Category)
    (children : List Category) (role : UD.DepRel) : Option AdpositionalProjection := do
  guard (linguistic host == some (.lex .ADP))
  let nominal := fun cat => [some (.lex .NOUN), some (.lex .PROPN), some (.lex .PRON)].contains
    (linguistic cat)
  -- A paired nominal delimiter is a different actual grammatical
  -- shape, not an ordinary single preposition or a semantic exception.
  -- No lexical spelling or legal consequence is inferred.
  if role == .obj then
    let [opening,body,closing] := children | none
    guard (linguistic opening == some (.lex .ADP) && (dependency opening).isNone &&
      nominal body && dependency body == some .obj &&
      linguistic closing == some (.lex .ADP) && (dependency closing).isNone)
    return ⟨0,1⟩
  let [(_, head)] := children.zipIdx.filter (fun (part, _) =>
    (dependency part).isNone && linguistic part == some (.lex .ADP)) | none
  let [(_, complement)] := children.zipIdx.filter (fun (part, _) =>
    dependency part == some role &&
      match role with
      | .obl => nominal part
      | .xcomp => [some .S, some (.lex .VERB), some (.lex .ADJ)].contains (linguistic part)
      | .ccomp | .advcl => linguistic part == some .S
      | _ => false) | none
  guard (children.zipIdx.all fun (part, index) =>
    index == head || index == complement ||
    (!(dependency part).any (fun relation =>
      [UD.DepRel.nsubj,.csubj,.obj,.iobj,.obl,.ccomp,.xcomp,.advcl].contains relation) &&
      !((dependency part).isNone && nominal part)))
  return ⟨head, complement⟩

/-- The common structural geometry of a clausal nominal qualifier with
a postposition and an independent grammatical suffix. The source reader
and parser audit consume exactly this layout; no spelling, semantic
value, temporal or spatial conclusion is implied by its shape. -/
structure ClausalNominalLayout (Node : Type u) where
  figure : Node
  clause : Node
  postposition : Node
  suffix : Node
  predicate : Node
  subject : Node

def ClausalNominalLayout.fromChildren? {Node : Type u}
    (category : Node → Option PhraseStructure.Cat)
    (dependency : Node → Option UD.DepRel)
    (unmarked adjunct terminal : Node → Bool)
    (same : Node → Node → Bool) (host owner : Node)
    (hostChildren ownerChildren clauseChildren : List Node) :
    Option (ClausalNominalLayout Node) := do
  let nominal := fun node => [some (.lex .NOUN),some (.lex .PROPN),some (.lex .PRON)].contains
    (category node)
  let true := nominal host && category owner == some (.lex .NOUN) &&
    adjunct owner && dependency owner == some .nmod | none
  let [clause,postposition,suffix] := ownerChildren | none
  let true := category clause == some .S && unmarked clause && !terminal clause &&
    category postposition == some (.lex .ADP) && terminal postposition &&
    !adjunct postposition && dependency postposition == some .case &&
    category suffix == some (.lex .PART) && terminal suffix &&
    !adjunct suffix && dependency suffix == some .case | none
  let [predicate] := clauseChildren.filter (fun node =>
    [some (.lex .VERB),some (.lex .ADJ)].contains (category node) && unmarked node) | none
  let [subject] := clauseChildren.filter (fun node =>
    [some UD.DepRel.nsubj,some .csubj].contains (dependency node)) | none
  let [(figure,headIndex)] := hostChildren.zipIdx.filter (fun (node,_) =>
    nominal node && unmarked node) | none
  let [(_,ownerIndex)] := hostChildren.zipIdx.filter (fun (node,_) => same node owner) | none
  if ownerIndex < headIndex then
    some ⟨figure,clause,postposition,suffix,predicate,subject⟩
  else none

end CnLaw.Syntax
