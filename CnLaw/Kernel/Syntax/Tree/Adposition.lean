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

end CnLaw.Syntax
