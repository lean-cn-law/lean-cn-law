import CnLaw.Kernel.Syntax.Tree.Static

/-! Structural binding and query participation are independent obligations.
These checks apply to explicitly audited inputs, not to every word with a POS tag. -/
namespace CnLaw.Syntax.SemanticCompleteness
open CnLaw.Organization Static

variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- Check an inherited token at its direct syntactic owner. The selected
source and occurrence are retained even for unnamed grammar words. -/
def directToken (parent : Cursor s) (position : Nat) (pos : UD.UPOS)
    (word : String) : Option (Cursor s) := do
  let id ← parent.node.children[position]?
  let token ← Cursor.at? s id
  guard (token.node.row.grammar.category == .lex pos && token.node.row.shape == .token word)
  return token

/-- A condition may be declared on the leaf or on a phrase selecting that
leaf. Require one active observation pointing at the exact named occurrence. -/
def inputLeaf {name : Lean.Name} (root : Hit s name) (key : Lean.Name) :
    Option (Cursor s) := do
  let leaf ← (query s key).toOption
  guard (leaf.node.children.isEmpty && root.node.start ≤ leaf.id && leaf.id ≤ root.id)
  let plan ← (interpret root).toOption
  guard (plan.inputs.count key == 1)
  return leaf.cursor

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
