import CnLaw.Kernel.Syntax.Tree.Core

/-! A checked native source quotation uses one traversal of the selected tree. -/

namespace CnLaw.Syntax
open CnLaw CnLaw.LegalModel
private def sourceWord (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) :
    Option String :=
  label.terminal?.map (fun (_, word) => word.text)

/-- Relative source nodes inherit the selected article. Explicit identities
and the declared paragraph must agree with that actual source. -/
def sourceAddressMatchesRoot (article : ArticleId) (paragraph : String)
    (address : Option ArticleId × LawSource.ArticlePosition) : Bool :=
  match address with
  | (explicit, .sentence parent _ _) =>
    explicit.all (· == article) && parent == paragraph
  | _ => false

def sourceRootConsistent
    (article : ArticleId) (paragraph : String)
    (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) : Bool :=
  (label.cat.note.bind (·.sourceAddress)).all (sourceAddressMatchesRoot article paragraph)

private def sourceWordsStep (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))
    (children : List (List String)) : List String :=
  if children.isEmpty then (sourceWord label).toList else children.flatten

def ClauseTree.sourceSummary (tree : ClauseTree Component) (article : ArticleId) (paragraph : String) :
    Bool × List String :=
  tree.fold fun label children =>
    (sourceRootConsistent article paragraph label && children.all Prod.fst,
     sourceWordsStep label (children.map Prod.snd))

private theorem sourceWord_fold_eq (tree : ClauseTree Component) :
    tree.leafList.filterMap sourceWord = tree.fold sourceWordsStep := by
  unfold RoseTree.leafList
  apply RoseTree.fold_hom
  intro a ps
  cases ps with
  | nil => cases h : sourceWord a <;> simp [sourceWordsStep, h]
  | cons p ps => simp [sourceWordsStep, List.filterMap_flatten]

private theorem ClauseTree.sourceSummary_words (tree : ClauseTree Component) (article : ArticleId) (paragraph : String) :
    (tree.sourceSummary article paragraph).2 = tree.leafList.filterMap sourceWord := by
  rw [sourceWord_fold_eq]
  unfold ClauseTree.sourceSummary
  apply RoseTree.fold_hom
  intro a ps
  rfl

theorem ClauseTree.sourceSummary_yield (tree : ClauseTree Component) (article : ArticleId) (paragraph : String) :
    (tree.sourceSummary article paragraph).2 = (PhraseStructure.Tree.yield tree).map SourceComponent.text := by
  rw [ClauseTree.sourceSummary_words]
  unfold PhraseStructure.Tree.yield PhraseStructure.Tree.terminals sourceWord
  simp [List.map_filterMap, Option.map_map, Function.comp_def]

theorem ClauseTree.sourceSummary_valid (tree : ClauseTree Component) (article : ArticleId) (paragraph : String) :
    (tree.sourceSummary article paragraph).1 = tree.values.all (sourceRootConsistent article paragraph) := by
  have h : tree.values.all (sourceRootConsistent article paragraph) =
      tree.fold (fun a ps => sourceRootConsistent article paragraph a && ps.all id) := by
    unfold RoseTree.values
    apply RoseTree.fold_hom (fun (ls : List (PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))) => List.all ls (sourceRootConsistent article paragraph))
    intro a ps
    simp [List.all_flatten]
  rw [h]
  unfold ClauseTree.sourceSummary
  apply RoseTree.fold_hom
  intro a ps
  simp [List.all_map]

def ClauseTree.checkedSourceQuotation? (tree : ClauseTree Component) (article : ArticleId) (paragraph : String) :
    Option String :=
  let result := tree.sourceSummary article paragraph
  if result.1 then some (String.join result.2) else none
private theorem map_modify_eq_of_preserved {α : Type u} {β : Type v} (f : α → β) (g : α → α)
    (h : ∀ a, f (g a) = f a) (xs : List α) (n : Nat) :
    (xs.modify n g).map f = xs.map f := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih => cases n <;> simp [h, ih]

theorem ClauseTree.components_text_eq_yield (tree : ClauseTree Component) :
    tree.components.map SourceComponent.text =
      (PhraseStructure.Tree.yield tree).map SourceComponent.text := by
  unfold ClauseTree.components
  split
  · rfl
  · split
    · rename_i cat word h
      split
      · rfl
      · apply map_modify_eq_of_preserved
        intro a
        split <;> rfl
    · rfl


theorem ClauseTree.checkedSourceQuotation_eq (tree : ClauseTree Component)
    (article : ArticleId) (paragraph : String)
    (valid : (tree.sourceSummary article paragraph).1 = true) :
    tree.checkedSourceQuotation? article paragraph =
      some (String.join (tree.components.map SourceComponent.text)) := by
  simp [ClauseTree.checkedSourceQuotation?, valid, ClauseTree.sourceSummary_yield,
    ClauseTree.components_text_eq_yield]

end CnLaw.Syntax
