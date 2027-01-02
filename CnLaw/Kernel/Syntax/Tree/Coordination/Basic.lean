import Linglib.Syntax.Tree.Cat.Basic
import Linglib.Data.UD.DepRel.Basic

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

/-- One native coordination layout, including a prefix of shared modifiers.
Member indices and modifier indices are paths in the same original parent.
No dependent can be silently omitted from a member-only projection. -/
structure CoordinationLayout where
  members : List Nat
  shared : List (Nat × AdjunctDistribution)
  deriving BEq

/-- Read terminal categories and attachment properties from the children
already present in the caller's representation. No intermediate tree. -/
def CoordinationLayout.fromChildren? {α : Type u}
    (terminal : α → Option PhraseStructure.Cat) (adjunct : α → Bool)
    (dependency : α → Option UD.DepRel) (distribution : α → AdjunctDistribution)
    (children : List (α × Bool)) : Option CoordinationLayout := do
  let constituents := children.zipIdx.filter fun ((node, _), _) =>
    terminal node != some (.lex .CCONJ) && terminal node != some (.lex .PUNCT)
  let modifiers := constituents.takeWhile fun (part, _) => adjunct part.1
  match constituents.drop modifiers.length with
  | (first, i) :: second :: rest =>
    if let some (_, start) := modifiers.head? then
      guard (children.zipIdx.all fun ((node, _), index) =>
        index ≤ start || index ≥ i || terminal node != some (.lex .PUNCT) ||
          dependency node == some .punct)
    let eligible := fun (part : α × Bool) => !adjunct part.1 && part.2
    guard (eligible first && (dependency first.1).isNone &&
      (second :: rest).all (fun (part, _) =>
        eligible part && dependency part.1 == some .conj))
    return ⟨i :: (second :: rest).map Prod.snd,
      modifiers.map (fun (part, index) => (index, distribution part.1))⟩
  | _ => none

end CnLaw.Syntax
