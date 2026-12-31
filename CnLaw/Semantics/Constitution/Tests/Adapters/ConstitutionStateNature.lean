-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Reference.Competition.Proofs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»

/-! Compare the four 2018 records using the compiled sentence, its own
modality and the typed roles. The independent extraction enters only at
the final comparison. Individual membership and sanctions remain outside it. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature
open CnLawNormVerify

open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.TemporalValidity
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNormVerify.ArticleAlignment

open CnLaw.Syntax.Static

variable {db : Registry Edition} {key : ProvisionId} {s : Selected db key}

private def node (s : Selected db key) (name : Lean.Name) : Option (Cursor s) := do
  return (← (query s name).toOption).cursor

private def natureRoles (s : Selected db key) : Option Unit := do
  guard ((← node s `stateNature.subject).identity == some ⟨"cn-prc"⟩)
  let category ← (← node s `stateNature.category).binding
  guard (category.referent == some (.organizationType ⟨"state"⟩))
  guard ((← node s `stateNature.ideology).identity == some ⟨"cn.constitution.socialism"⟩)
  let regime ← node s `stateNature.regime
  guard (regime.identity == some ⟨"cn.constitution.peoplesDemocraticDictatorship"⟩)
  let leadership ← node s `stateNature.leadershipRef
  let foundation ← node s `stateNature.foundationRef
  let [host] := s.record.tree.index.nodes.filter (fun n =>
    n.children.contains regime.id && n.children.length == 2) |>.toList | none
  let [modifier, target] := host.children | none
  let clause ← Cursor.at? s modifier
  guard (target == regime.id && clause.node.row.grammar.dependency == some .acl &&
    clause.node.children.head? == some leadership.id && clause.node.children.getLast? == some foundation.id &&
    foundation.node.row.grammar.dependency == some .conj)
  let workers ← leadership.role .nsubj
  let leading ← node s `stateNature.leading
  guard (workers.id == (← node s `stateNature.workers).id &&
    workers.identity == some ⟨"cn.constitution.workerClass"⟩ &&
    leadership.node.children.contains leading.id &&
    leading.identity == some ⟨"cn.constitution.art1.workerLeadership"⟩)
  let basis ← foundation.role .obl
  guard (basis.id == (← node s `stateNature.alliance).id &&
    basis.identity == some ⟨"cn.constitution.workerPeasantAlliance"⟩ &&
    (← node s `stateNature.allianceHead).identity == basis.identity)
  let parts ← node s `stateNature.allianceConstituentLabels
  guard (basis.node.children.contains parts.id &&
    (← parts.children).map (·.identity) == [some ⟨"cn.constitution.art1.worker"⟩,
      some ⟨"cn.constitution.art1.peasant"⟩])

private def systemRoles (s : Selected db key) : Option Unit := do
  let owner ← node s `fundamentalSystem.owner
  let .ok prc := owner.resolve `stateNature.prcTerm | none
  let term ← node s `fundamentalSystem.socialismInterpretations
  let .ok ideology := term.resolve `stateNature.socialismTerm | none
  guard (prc.targetKey == article1.key `stateNature && ideology.targetKey == prc.targetKey &&
    prc.origin.identity == some ⟨"cn-prc"⟩ &&
    ideology.origin.identity == some ⟨"cn.constitution.socialism"⟩ &&
    (← node s `fundamentalSystem.role).identity == some ⟨"cn.constitution.fundamental"⟩ &&
    (← node s `fundamentalSystem.classification).identity == some ⟨"cn.constitution.socialistSystem"⟩)
  let actual ← (article1.autoCompetition db `fundamentalSystem `socialismInterpretations
    (articlePreparedWindows.windowIndex (articlePreparedWindows.recordedFrom .enacted1982))).toOption
  guard (actual.contest.proof.certificates.size == 3 && actual.selected.edition == .amended2018 &&
    actual.origin.id == (← node actual.selected `fundamentalSystem.socialismInterpretations).id)

private def partyRoles (root : Cursor s) : Option Unit := do
  let reading : LegalModel.ConceptReading :=
    {source := s.record.site.source, methods := [.literal], conclusion := "特征关系", scopeNote := "同版角色与属性" }
  let .ok relation := root.relation articlePreparedWindows dateClock reading | none
  let expected : List (ObjectId × ObjectId) := [
    (⟨"role.subject"⟩, ⟨"cn.constitution.socialismWithChineseCharacteristics"⟩),
    (⟨"role.actor"⟩, ⟨"cn-cpc"⟩),
    (⟨"role.action"⟩, ⟨"cn.constitution.art1.partyLeadership"⟩)]
  let supported : CnLaw.LegalModel.ConceptReading → Day → Bool := fun reading day =>
    reading.source == s.record.site.source && day == 20180311
  guard (relation.matchesRoles expected &&
    relation.history.uniqueAttributeAt supported ⟨"property.feature-kind"⟩ 20180311 ==
      some ⟨"cn.constitution.art1.essentialFeature"⟩ &&
    TemporalObjectRelation.uniqueAttributeAtFor [relation] expected supported ⟨"property.degree"⟩ 20180311 ==
      some ⟨"cn.constitution.art1.highestDegree"⟩ &&
    (TemporalObjectRelation.uniqueAttributeAtFor [relation] expected (fun _ _ => true)
      ⟨"property.degree"⟩ 20180310).isNone)

/-- Either positive observation suffices. A negative answer needs two
negative observations, leaving every other combination unresolved. -/
private theorem subjectTruth (a b : Option Bool) :
    CnLaw.Interpretation.NodeObservation.orKnown a b =
      (if a == some true || b == some true then some true
       else if a == some false && b == some false then some false else none) := by
  cases a with
  | none => cases b with
    | none => rfl
    | some y => cases y <;> rfl
  | some x => cases b with
    | none => cases x <;> rfl
    | some y => cases x <;> cases y <;> rfl

private def prohibition (root : Cursor s) (kind : NKind) : Option Norm := do
  let [verb, stop] ← root.children | none
  let [_, clause] ← verb.children | none
  let frame ← clause.frame
  let [quantifier, actors] ← frame.subject.children | none
  let [org, link, person] ← actors.children | none
  let [act, object] ← frame.predicate.children | none
  let some (.quantifier .universal) := (← quantifier.binding).meaning | none
  guard (kind == .prohibition && act.identity == some ⟨"cn.constitution.art1.damage"⟩ &&
    (← org.binding).referent == some RelationClaims.Category.organizationRef &&
    (← person.binding).referent == some RelationClaims.Category.personRef &&
    (← node s `prohibitUndermine.systemHead).identity == some ⟨"cn.constitution.art1.systemCategory"⟩ &&
    object.id == frame.object.id)
  let .ok system := object.resolve `fundamentalSystem.socialistSystemTerm | none
  let .ok anchor := system.origin.readingAnchor | none
  guard (system.targetKey == article1.key `fundamentalSystem &&
    (← node system.target `fundamentalSystem.socialismInterpretations).id == anchor.id)
  systemRoles system.target
  guard (Cursor.spelling stop == "。" && Cursor.spelling quantifier == "任何" &&
    Cursor.spelling org == "组织" && Cursor.spelling link == "或者" && Cursor.spelling person == "个人" &&
    Cursor.spelling act == "破坏" && (← object.children).map Cursor.spelling == ["社会主义","制度"])
  embeddedPredication root kind

private def reviewInputs : List Author := registered_articles%

private def reviewed (owner : Lean.Name) (kind : NKind) : Review Edition :=
  reviewed2018 reviewInputs article1 owner [owner ++ `modality] kind
    fun {_} {_} {selected} root mode => do
      match owner with
      | `stateNature => natureRoles selected
      | `fundamentalSystem => systemRoles selected
      | `partyLeadership => partyRoles root
      | `prohibitUndermine => return ← prohibition root mode
      | _ => none
      simplePredication root mode

def nature : CheckedSentence.Binding Edition := ⟨article1, reviewed `stateNature .definition⟩
def system : CheckedSentence.Binding Edition := ⟨article1, reviewed `fundamentalSystem .definition⟩
def party : CheckedSentence.Binding Edition := ⟨article1, reviewed `partyLeadership .definition⟩
def ban : CheckedSentence.Binding Edition := ⟨article1, reviewed `prohibitUndermine .prohibition⟩

#guard [nature,system,party,ban].all (·.describe.isSome)

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature
