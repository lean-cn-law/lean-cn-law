import CnLaw.Kernel.Syntax.Tree.Retained

namespace CnLaw.Syntax

/-- Lexical category/attachment changes reuse exactly the existing children.
In particular no source words or their legal payloads are copied or replaced. -/
theorem RetainedPhraseLabel.lexical_children (pos : UD.UPOS)
    (attachment : PhraseStructure.Tree.PhraseKind) (dependency : Option UD.DepRel)
    (category : ClauseCategory Component) (kind : PhraseStructure.Tree.PhraseKind)
    (children : List (ClauseTree Component)) :
    ((RetainedPhraseLabel.apply ⟨.lex pos, attachment, dependency⟩
      (RoseTree.node (.phrase category kind) children)).map (·.children)) = some children := by
  cases dependency <;> simp [RetainedPhraseLabel.apply, ClauseTree.withDependency, ClauseTree.annotate, PhraseStructure.Tree.Label.cat, RoseTree.children]

/-- An edition-local role override never licenses a different actual parent
role, even if the stale slot name and lexical value are unchanged. -/
theorem ClauseTree.localIndexedValueAt_rejectsRole
    (anchor actual : Anchor) (base : Option PhraseKind) (role : PhraseKind)
    (coordinated : Bool) (selection : RetainedRoleSelection) (value : Value)
    (sameSlot : actual.slot = anchor.slot) (wrongRole : role ≠ selection.selected) :
    ClauseTree.localIndexedValueAt
      [(actual, some role, base, coordinated, some selection)] anchor value = none := by
  simp only [ClauseTree.localIndexedValueAt, List.filter_cons, sameSlot, beq_self_eq_true,
    List.filter_nil, ite_true]
  simp [wrongRole] <;> (intro _ _ witness impossible
                      change (none : Option PUnit) = some witness at impossible
                      cases impossible)

end CnLaw.Syntax
