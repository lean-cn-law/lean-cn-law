import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Nominal

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}

omit [DecidableEq E] in
/-- A local pronominal link identifies an earlier occurrence, even if
the same legal entity occurs again in the following event. -/
def Cursor.antecedent (c : Cursor s) : Except Failure (Cursor s) := do
  let [name] := c.node.row.grammar.references.filterMap (fun link =>
    match link with
    | .alias here target .unchanged => if c.node.row.names.contains here then some target else none
    | _ => none) | throw .missingField
  let h ← query s name
  unless h.id < c.node.start do throw .wrongSource
  return h.cursor

structure CompletionKey where
  site : Site
  occurrence : Nat
  event : ObjectId
  incumbent : ObjectId
  actor : ObjectId
  actorType : ObjectId
  successor : ObjectId
  successorType : ObjectId
  deriving DecidableEq

structure Completion (s : Selected db key) where
  private mk ::
  verb : Cursor s
  antecedent : Cursor s
  target : Cursor s
  actorType : ObjectId
  successorType : ObjectId

/-- An event inside the temporal adjunct ends the continuing state. The
negative operation applies to completion, not the participants. -/
def Cursor.completion (verb : Cursor s) : Except Failure (Completion s) := do
  unless verb.node.row.grammar.category == .lex .VERB &&
      (← verb.operation) == .negation do throw .wrongSource
  let some embedded := verb.parent? | throw .invalidTree
  let some [actor,action,target] := embedded.children | throw .wrongSource
  unless action.id == verb.id && actor.node.row.grammar.category == .lex .NOUN &&
      target.node.row.grammar.category == .lex .NOUN do throw .wrongSource
  let some adjunct := embedded.parent? | throw .invalidTree
  unless adjunct.node.row.grammar.category == .lex .ADP &&
      adjunct.node.row.grammar.attachment == .adjunction do throw .wrongSource
  let some host := adjunct.parent? | throw .invalidTree
  let some pronoun := host.role .nsubj | throw .missingField
  let earlier ← pronoun.antecedent
  let some words := actor.children | throw .invalidTree
  let [actorHead] := words.filter (fun w =>
    w.node.row.grammar.dependency.isNone &&
      [PhraseStructure.Cat.lex .NOUN,.lex .PROPN].contains w.node.row.grammar.category)
    | throw .missingField
  let targetHead ← target.nominalHead
  let successor ← targetHead.objectId
  unless (← earlier.objectId) == successor do throw .wrongSource
  return ⟨verb,earlier,targetHead,← actorHead.objectId,successor⟩

omit [DecidableEq E] in
def Completion.demand (rule : Completion s) (event incumbent actor successor : ObjectId) :
    CompletionKey :=
  ⟨s.record.site,rule.verb.id,event,incumbent,actor,rule.actorType,successor,rule.successorType⟩

omit [DecidableEq E] in
def Completion.continues (rule : Completion s) (event incumbent actor successor : ObjectId)
    (facts : List (CompletionKey × FactStatus)) : FactStatus :=
  ((observed facts (rule.demand event incumbent actor successor)).getD .undetermined).not

omit [DecidableEq E] in
theorem Completion.continues_observed (rule : Completion s)
    (event incumbent actor successor : ObjectId) (status : FactStatus) :
    rule.continues event incumbent actor successor
      [(rule.demand event incumbent actor successor,status)] = status.not := by
  simp [Completion.continues,observed]

end CnLaw.Syntax.Static
