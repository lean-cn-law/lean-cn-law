import CnLaw.Syntax.Article

/-! Structural binding and query participation are independent obligations.
These checks apply to explicitly audited inputs, not to every word with a POS tag. -/
namespace CnLaw.Syntax.SemanticCompleteness
open CnLaw.LegalModel CnLaw.Organization

/-- Locate one marked source leaf. Callers must separately require its
generated model field and test its effect on the real query. -/
def hasUniqueInputLeaf (tree : ClauseTree ReviewTypeBinding) (key : Lean.Name) : Bool :=
  match tree.subtrees.filter (fun part =>
      (part.value.cat.note.bind (·.conditionInput)) == some key) with
  | [part] => part.value.terminal?.isSome
  | [scope, part] =>
    (match scope.value with | .phrase _ .adjunction => true | _ => false) &&
      part.value.terminal?.isSome && (scope.subtrees.filter fun item =>
        item.value.terminal?.isSome && (item.value.cat.note.bind (·.conditionInput)) == some key).length == 1
  | _ => false

/-- Resolve an inherited model from the elaborated, edition-selected sentence.
The request must locate a unique source slot and an actual generated model for
that occurrence. A displayed label or a repeated spelling is not evidence. -/
def resolvedProjection (sentence : ArticleSentence) (instant : Type) (slot : Lean.Name)
    (expectedWord : String) : Option GeneratedNodeModel := do
  let occurrences := (PhraseStructure.Tree.terminals sentence.tree.tree).zipIdx.filter
    (fun ((category, _), _) => category.slot == some slot)
  let [((_, word), position)] := occurrences | none
  unless word == expectedWord do none
  let [(_, generated)] := (sentence.generatedSyntaxModels instant).filter
      (fun (i, _) => i == position) | none
  unless generated.model.reading.source.provision == sentence.tree.reading.source.provision do none
  return generated

/-- The query branch and intended results for a single material input. The
checker supplies all three evidence states; a constant expectation is not a
witness that the input changes the selected observation. -/
structure EvidenceProbe (Key Output : Type) where
  input : Key
  established : Output
  negated : Output
  undetermined : Output

/-- Vary exactly one keyed input. Gate failures name the affected input, even
when a query ignores it or silently turns missing evidence into a negative. -/
def ignoredInputs [BEq Key] [BEq Output]
    (query : (Key → FactStatus) → Output) (baseline : Key → FactStatus)
    (probes : List (EvidenceProbe Key Output)) : List Key :=
  probes.filterMap fun probe =>
    let check := fun state expected =>
      query (fun key => if key == probe.input then state else baseline key) == expected
    if probe.established != probe.negated && probe.established != probe.undetermined &&
       probe.negated != probe.undetermined &&
       check .established probe.established && check .negated probe.negated &&
       check .undetermined probe.undetermined then none else some probe.input

end CnLaw.Syntax.SemanticCompleteness
