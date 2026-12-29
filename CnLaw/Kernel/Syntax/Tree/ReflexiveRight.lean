import CnLaw.Kernel.Syntax.Tree.ClassifiedDuty

/-! Universal rights whose content concerns the holder's own object. -/
namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization
variable {E T : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure ReflexiveRight (s : Selected db key) where
  private mk ::
  holder : SubjectClass s
  modal : Cursor s
  right : ObjectId
  owner : Cursor s
  target : ObjectId
  facets : List ObjectId
  actions : List ObjectId
  linking : Clause.Linking

/-- Read one branch at a time. The pronoun must point to the actual subject
occurrence, even when another occurrence has the same legal identity. -/
private def readRight [DecidableEq E] (holder : SubjectClass s) (branch : Cursor s) :
    Option (ReflexiveRight s) := do
  let [each,modal,object] ← branch.children | none
  guard (each.node.row.grammar.category == .lex .ADV &&
    (← each.binding).meaning == some (.quantifier .universal) && modal.modality == some .right)
  let [modifier,head] ← object.children | none
  guard (modal.node.row.grammar.category == .lex .VERB && head.node.row.grammar.category == .lex .NOUN)
  guard (modifier.node.row.grammar.attachment == .adjunction)
  let [verbs,possessed,marker] ← modifier.children | none
  let [possessor,target] ← possessed.children | none
  let [owner,particle] ← possessor.children | none
  guard (possessor.node.row.grammar.attachment == .adjunction &&
    owner.node.row.grammar.category == .lex .PRON &&
    particle.node.row.grammar.category == .lex .PART &&
    marker.node.row.grammar.category == .lex .PART)
  let [.alias _ ref _] := owner.node.row.grammar.references | none
  guard ((← (query s ref).toOption).cursor.id == holder.head.id &&
    owner.identity == some holder.category)
  let [first,join,second] ← verbs.children | none
  let some (.linking linking) := (← join.binding).meaning | none
  guard (join.node.row.grammar.category == .lex .CCONJ &&
    first.node.row.grammar.category == .lex .VERB && second.node.row.grammar.category == .lex .VERB)
  let actions ← [first,second].mapM Cursor.identity
  let parts ← target.children
  guard (parts.all (·.node.row.grammar.category == .lex .NOUN))
  let facets ← parts.mapM Cursor.identity
  guard (!facets.isEmpty && facets.Nodup && actions.Nodup)
  return ⟨holder,modal,← head.identity,owner,← target.identity,facets,actions,linking⟩

def Cursor.reflexiveRights [DecidableEq E] (root : Cursor s) :
    Option (List (ReflexiveRight s)) := do
  let [subject,predicate,stop] ← root.children | none
  guard (stop.node.row.grammar.category == .lex .PUNCT)
  let [holder] ← subject.subjectClasses.toOption | none
  let branches := (← predicate.children).filter (·.node.row.grammar.category != .lex .PUNCT)
  let first :: rest := branches | none
  guard (first.node.row.grammar.dependency.isNone &&
    rest.all (·.node.row.grammar.dependency == some .conj))
  guard (branches.all (·.node.row.grammar.category == .lex .VERB))
  let rights ← branches.mapM (readRight holder)
  guard ((rights.map (·.right)).Nodup && (rights.flatMap fun r => r.target :: r.facets).Nodup)
  return rights

def ReflexiveRight.actionsFor [DecidableEq T] (r : ReflexiveRight s) (event : T)
    (person owner facet : ObjectId) (facts : Observations T) : Option (List ObjectId) := do
  guard (person == owner && (r.facets.contains facet || r.target == facet))
  match r.holder.status event person facts with
  | .established => some r.actions
  | .negated => some []
  | .undetermined => none

theorem ReflexiveRight.ownFacet [DecidableEq T] (r : ReflexiveRight s) (event : T)
    (person facet : ObjectId) (facts : Observations T) (member : facet ∈ r.facets) :
    r.actionsFor event person person facet facts =
      match r.holder.status event person facts with
      | .established => some r.actions
      | .negated => some []
      | .undetermined => none := by
  simp [actionsFor, member]

end CnLaw.Syntax.Static
