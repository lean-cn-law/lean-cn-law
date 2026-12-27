import CnLaw.Kernel.Syntax.Tree.SharedAdjunct

namespace CnLaw.Syntax

/-- An overt local subject cannot be overwritten by coordination inheritance. -/
theorem ClauseTree.coordinatedClauseSubject_none_of_localSubject
    (tree node : ClauseTree Component) (path : GornAddress)
    (actual : tree.subtreeAt path = some node)
    (subject : ∃ child ∈ node.children, child.value.cat.dependency = some UD.DepRel.nsubj ∨
      child.value.cat.dependency = some UD.DepRel.csubj) :
    tree.coordinatedClauseSubject? path = none := by
  simp [ClauseTree.coordinatedClauseSubject?, actual]
  intro _ absent
  obtain ⟨child, member, alternative⟩ := subject
  rcases alternative with nominal | clausal
  · exact False.elim ((absent child member).1 nominal)
  · exact False.elim ((absent child member).2 clausal)

/-- Only a selected clause can inherit an outer subject. -/
theorem ClauseTree.coordinatedClauseSubject_none_of_nonClause
    (tree node : ClauseTree Component) (path : GornAddress)
    (actual : tree.subtreeAt path = some node)
    (nonClause : node.value.cat.linguistic ≠ some .S) :
    tree.coordinatedClauseSubject? path = none := by
  simp [ClauseTree.coordinatedClauseSubject?, actual, nonClause]

end CnLaw.Syntax
