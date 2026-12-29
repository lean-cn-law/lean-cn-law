import Linglib.Data.UD.DepRel
import Linglib.Syntax.Tree.Cat
import Linglib.Syntax.Tree.Basic

/-! Structural coordination is shared by source and review projections. -/
namespace CnLaw.Syntax

/-- Whether a modifier of a whole coordination also applies to each conjunct.
Unresolved or collective attachment does not justify per-conjunct propagation. -/
inductive AdjunctDistribution where
  | distributive | collective | unresolved
  deriving DecidableEq, Repr

/-- The declared parent determines its grammatical category. Nominalized
adjectives and pronominal members can be nominal conjuncts; adjectival
predicates can be verbal conjuncts. A marked role and constituent geometry
remain required. An unmarked verb is not a nominal merely because it has
a legal-object identity. -/
def coordinationCompatible (parent member : UD.UPOS) : Bool :=
  parent == member ||
    (parent == .NOUN && [.PROPN, .PRON, .ADJ].contains member) ||
    (parent == .VERB && member == .ADJ)

def labelIsAdjunct (label : PhraseStructure.Tree.Label Category Word) : Bool :=
  match label with
  | .phrase _ .adjunction => true
  | _ => false

def labelAttachedPunctuation (linguistic : Category → Option PhraseStructure.Cat)
    (dependency : Category → Option UD.DepRel) (label : PhraseStructure.Tree.Label Category Word) : Bool :=
  match label with
  | .terminal cat _ => linguistic cat == some (.lex .PUNCT) && dependency cat == some .punct
  | _ => false

/-- One native coordination layout, including a prefix of shared modifiers.
Member indices and modifier indices are paths in the same original parent.
No dependent can be silently omitted from a member-only projection. -/
structure CoordinationLayout where
  members : List Nat
  shared : List (Nat × AdjunctDistribution)
  deriving BEq

/-- The direct native child labels determine the same ordered member and
shared-modifier layout for typed and review trees. The caller's eligibility
policy alone may distinguish lexical classes (for mixed observed conditions,
all actual condition classes are eligible). No descendant is projected. -/
def CoordinationLayout.fromLabels? {Category : Type u} {Word : Type v}
    (linguistic : Category → Option PhraseStructure.Cat)
    (dependency : Category → Option UD.DepRel)
    (distribution : Category → AdjunctDistribution)
    (children : List (PhraseStructure.Tree.Label Category Word × Bool)) :
    Option CoordinationLayout := do
  let constituents := children.zipIdx.filter fun ((label, _), _) =>
    match label with
    | .terminal cat _ => linguistic cat != some (.lex .CCONJ) && linguistic cat != some (.lex .PUNCT)
    | _ => true
  let modifiers := constituents.takeWhile (fun (part, _) => labelIsAdjunct part.1)
  let members := constituents.drop modifiers.length
  match members with
  | (first, i) :: second :: rest =>
    if let some (_, start) := modifiers.head? then
      guard (children.zipIdx.all fun ((label, _), index) =>
        index ≤ start || index ≥ i ||
          (match label with
           | .terminal cat _ => linguistic cat != some (.lex .PUNCT) ||
               labelAttachedPunctuation linguistic dependency label
           | _ => true))
    let checkMember := fun (part : PhraseStructure.Tree.Label Category Word × Bool) =>
      !labelIsAdjunct part.1 && part.2
    guard (checkMember first && (dependency first.1.cat).isNone &&
      (second :: rest).all (fun (part, _) =>
        checkMember part && dependency part.1.cat == some .conj))
    return ⟨i :: (second :: rest).map Prod.snd,
      modifiers.map (fun (part, index) => (index, distribution part.1.cat))⟩
  | _ => none

end CnLaw.Syntax
