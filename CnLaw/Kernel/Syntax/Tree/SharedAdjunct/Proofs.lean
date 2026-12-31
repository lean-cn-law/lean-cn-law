import CnLaw.Kernel.Syntax.Tree.SharedAdjunct

namespace CnLaw.Syntax

/-- An overt local subject cannot be overwritten by coordination inheritance. -/
theorem ClauseTree.coordinatedClauseSubject_none_of_localSubject
    (tree node : ClauseTree Component) (path : GornAddress)
    (actual : tree.subtreeAt path = some node)
    (subject : ∃ child ∈ node.children, child.value.cat.dependency = some UD.DepRel.nsubj ∨
      child.value.cat.dependency = some UD.DepRel.csubj) :
    tree.coordinatedClauseSubject? path = none := by
  have present : node.children.any (fun child =>
      [some UD.DepRel.nsubj, some UD.DepRel.csubj].contains child.value.cat.dependency) = true := by
    rw [List.any_eq_true]
    obtain ⟨child, member, alternative⟩ := subject
    rcases alternative with nominal | clausal
    · exact ⟨child, member, by simp [nominal]⟩
    · exact ⟨child, member, by simp [clausal]⟩
  simp only [ClauseTree.coordinatedClauseSubject?, actual, present] <;> simp [guard]

/-- Only a selected clause can inherit an outer subject. -/
theorem ClauseTree.coordinatedClauseSubject_none_of_nonClause
    (tree node : ClauseTree Component) (path : GornAddress)
    (actual : tree.subtreeAt path = some node)
    (nonClause : node.value.cat.linguistic ≠ some .S) :
    tree.coordinatedClauseSubject? path = none := by
  simp [ClauseTree.coordinatedClauseSubject?, actual, nonClause, guard]

end CnLaw.Syntax
