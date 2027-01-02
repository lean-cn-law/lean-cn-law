import Init

namespace CnLaw.Syntax

/-- Inference never falls back to the default after an explicit failed choice. -/
inductive SyntaxSelectionError where
  | invalidCandidateTree | unknownCandidate | noRuleForCandidate
  deriving DecidableEq, Repr

/-- Evidence distinguishes the chosen model on the same input, or proves that
the selected observation is unchanged. The latter does not fabricate a counterexample. -/
inductive SyntaxModelEvidence {Model Input Output : Type} (observe : Model → Input → Output) (defaultModel alternative : Model) where
  | equivalent (proof : ∀ input, observe alternative input = observe defaultModel input)
  | different (input : Input) (proof : observe alternative input ≠ observe defaultModel input)

structure SyntaxModelAlternative {Model Input Output : Type} (defaultModel : Model) (observe : Model → Input → Output) where
  key : Lean.Name
  model : Model
  evidence : SyntaxModelEvidence observe defaultModel model

def SyntaxModelAlternative.selectFromKeys {Model Input Output : Type}
    (origins : Option (List Lean.Name)) (name : Lean.Name)
    (defaultModel : Model) {observe : Model → Input → Output}
    (alternatives : List (SyntaxModelAlternative defaultModel observe)) :
    Except SyntaxSelectionError Model := do
  let some candidates := origins | throw .invalidCandidateTree
  match candidates.filter (· == name) with
  | [] => throw .unknownCandidate
  | [_] =>
    match alternatives.filter (·.key == name) with
    | [alternative] => return alternative.model
    | [] => throw .noRuleForCandidate
    | _ => throw .invalidCandidateTree
  | _ => throw .invalidCandidateTree

end CnLaw.Syntax
