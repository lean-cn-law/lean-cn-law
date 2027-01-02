-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence

namespace CnLaw.Semantics.Constitution.Tests.ConstituencyEvidence
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open InstitutionEvidence

variable {db : Registry Edition} {k : ProvisionId} {s : Selected db k}

/-- Select by the territorial qualifier of the owner, including any local
relative clause. Missing district evidence cannot select either reading. -/
def branch (clauses : Cursor s) (area : ObjectId) (districts : Option Bool) :
    Option (Cursor s × ObjectRef × ObjectId) := do
  let alternatives := (← clauses.children).filter (·.node.row.grammar.category == .S)
  let mut matchesFound : List (Cursor s × ObjectRef × ObjectId) := []
  for clause in alternatives do
    let subject ← clause.role .nsubj
    let owner ← subject.role .nmod
    let qualification ← owner.role .nmod
    let [group,particle] ← qualification.children | none
    guard (particle.node.row.grammar.category == .lex .PART)
    for item in (← group.coordination).members do
      let head ← item.nominalHead.toOption
      let kind ← categoryAt administrativeDivisionSystem head
      if kind != area then continue
      let relatives ← item.children
      let restrictions := relatives.filter (·.node.row.grammar.dependency == some .acl)
      if !restrictions.isEmpty then
        let [relative] := restrictions | none
        let [action] := (← relative.children).filter
          (fun x => x.node.row.grammar.category == .lex .VERB) | none
        guard (relative.node.row.grammar.adjunction &&
          idAt action == some ⟨"cn.constitution.art30.citySubdivision"⟩ &&
          categoryAt administrativeDivisionSystem (← relative.role .obj) == some ⟨"cn.category.administrative-division.municipal-district"⟩)
        let status := (relative.node.row.group.getD .all).evaluate
          (districts.elim .undetermined FactStatus.ofBool) []
        if status != .established then continue
      let [predicate] := (← clause.children).filter
        (fun c => c.node.row.grammar.category == .lex .VERB) | none
      matchesFound := (predicate,← refAt owner,← idAt subject) :: matchesFound
  let [selected] := matchesFound | none
  return selected

def electionScope (clauses : Cursor s) (area : ObjectId) (districts : Option Bool) :
    Option (ObjectRef × ObjectId × ObjectRef × ObjectId × ObjectId) := do
  let (verb,owner,seat) ← branch clauses area districts
  let (_,agent) ← (← verb.role .obl).adposition .obl
  let actor ← refAt agent
  let mode ← match actor with
    | .category .. => do idAt (← agent.role .nmod)
    | .object _ => do idAt (← verb.role .advmod)
    | _ => none
  let [action] := (← verb.children).filter (·.node.row.grammar.category == .lex .VERB) | none
  return (actor,mode,owner,seat,← idAt action)

/-- The mandate and the later act retain separate event identifiers. -/
def election (facts : RelationClaims.EvidenceAt Nat) (clauses : Cursor s)
    (area : ObjectId) (districts : Option Bool) (event actor body candidate : ObjectId) : Option Bool := do
  let (elector,mode,owner,seat,action) ← electionScope clauses area districts
  let .category sys kind := owner | none
  let roleKeys : List (ObjectId × ObjectId) ← match elector with
    | .category system category => some [(⟨"role.actorSystem"⟩,system),(⟨"role.actorKind"⟩,category)]
    | .object id => some [(⟨"role.actorKind"⟩,id)]
    | _ => none
  facts.answer action (roleKeys ++ [(⟨"role.mode"⟩,mode),(⟨"role.bodySystem"⟩,sys),
    (⟨"role.bodyKind"⟩,kind),(⟨"role.areaKind"⟩,area),(⟨"role.position"⟩,seat),
    (⟨"role.event"⟩,event),(⟨"role.actor"⟩,actor),(⟨"role.body"⟩,body),(⟨"role.candidate"⟩,candidate)])

end CnLaw.Semantics.Constitution.Tests.ConstituencyEvidence
