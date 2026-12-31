-- @audit-support
import CnLaw.Kernel.Syntax.Tree.ReflexiveRight
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»

namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations
open CnLawNormVerify CnLawNormVerify.ArticleAlignment CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization GeneralPrinciple EthnicRelations StateInstitution

def inputs : List Author := registered_articles%

variable {db : Registry Edition} {key : ProvisionId} {s : Selected db key}

private def id4 (key : String) : ObjectId := ⟨"cn.constitution.art4." ++ key⟩

private def word (s : Selected db key) (name : Lean.Name) : Option (Cursor s) := do
  return (← (query s name).toOption).cursor

private def universally (s : Selected db key) (owner : Lean.Name) (names : List Lean.Name) :
    Option Unit := do
  for name in names do
    guard ((← (← word s (owner ++ name)).binding).meaning == some (.quantifier .universal))

private def objectAt (c : Cursor s) (term : Lean.Name) (id : ObjectId) : Option Unit := do
  let link ← (c.resolve term).toOption
  guard (link.origin.identity == some id)

def principle (root : Cursor s) (kind : NKind) : Option Norm := do
  let owner := `ethnicEquality
  universally s owner [`quantifier,`uniformScope]
  objectAt (← word s (owner ++ `state)) `stateNature.prcTerm ⟨"cn-prc"⟩
  let community ← word s (owner ++ `community)
  let relation ← word s (owner ++ `relation)
  guard (community.identity == some (id4 "ethnicCommunities") &&
    relation.identity == some ((⟨"cn.relation.ethnicEquality"⟩ : ObjectId)))
  simplePredication root kind

def rights (root : Cursor s) (kind : NKind) : Option Norm := do
  let owner := `protectionAndRelations
  universally s owner [`minorityScope,`communityScope]
  let protect ← (← word s (owner ++ `protect)).predication.toOption
  guard (protect.subject.identity == some ⟨"cn-prc"⟩ && protect.modality == some .duty &&
    protect.predicate.identity == some (id4 "protectRightsInterests"))
  let targets ← protect.targets.toOption
  guard (targets.mapM (·.member.identity) == some [id4 "protectedRights",id4 "protectedInterests"])
  for target in targets do
    let [possessor,legal] := target.modifiers | none
    let [_,minority,_] ← possessor.children | none
    let [lawful,_] ← legal.children | none
    guard (possessor.node.row.grammar.dependency == some .nmod &&
      legal.node.row.grammar.dependency == some .amod &&
      minority.identity == some (id4 "ethnicMinorities") && lawful.identity == some (id4 "lawful"))
  for (name,action) in [(`maintain,"maintainRelations"),(`develop,"developRelations")] do
    let frame ← (← word s (owner ++ name)).predication.toOption
    let [possessor,qualities,relations] ← frame.object.children | none
    let [_,community,_] ← possessor.children | none
    let terms := (← qualities.children).filterMap Cursor.identity
    guard (frame.subject.id == protect.subject.id && frame.modality == some .duty &&
      frame.predicate.identity == some (id4 action) && community.identity == some (id4 "ethnicCommunities") &&
      relations.identity == some (id4 "interethnicRelations") &&
      possessor.node.row.grammar.dependency == some .nmod &&
      qualities.node.row.grammar.dependency == some .amod &&
      terms == ([⟨"cn.relation.ethnicEquality"⟩,⟨"cn.relation.ethnicUnity"⟩,⟨"cn.relation.ethnicMutualAssistance"⟩] ++
        if s.edition == .amended2018 then [⟨"cn.relation.ethnicHarmony"⟩] else []))
  simplePredication root kind

def development (root : Cursor s) (kind : NKind) : Option Norm := do
  let owner := `minorityDevelopment
  let [state,basis,comma,help,stop] ← root.children | none
  objectAt state `protectionAndRelations.stateActorTerm ⟨"cn-prc"⟩
  universally s owner [`groupScope,`areaScope]
  let [_,grounds] ← basis.children | none
  let group ← grounds.projectedGroup
  guard (group.members.mapM Cursor.identity == some [id4 "minorityFeatures",id4 "minorityNeeds"] &&
    basis.node.row.grammar.dependency == some .advmod)
  for member in group.members do
    let [modifier] ← group.modifiersFor member | none
    let [_,minority,_] ← modifier.children | none
    objectAt minority `protectionAndRelations.minorityTerm (id4 "ethnicMinorities")
  let action ← (← word s (owner ++ `assist)).predication.toOption
  let [_,beneficiary,area] ← action.object.children | none
  objectAt beneficiary `protectionAndRelations.minorityTerm (id4 "ethnicMinorities")
  let goal ← help.role .xcomp
  let [speed,development] ← goal.children | none
  let [modifier,head] ← development.children | none
  let fields ← modifier.projectedGroup
  guard (action.subject.id == state.id && action.modality == some .duty &&
    action.predicate.identity == some (id4 "assistDevelopment") &&
    area.identity == some (id4 "ethnicMinorityAreas") &&
    speed.identity == some (id4 "accelerateDevelopment") &&
    (goal.role .nsubj).isNone && (goal.role .obj).map (·.id) == some development.id &&
    head.identity == some (id4 "minorityAreaDevelopment") &&
    fields.members.mapM Cursor.identity == some [id4 "economicDevelopment",id4 "culturalDevelopment"] &&
    comma.spelling == "，" && stop.spelling == "。")
  return {
    kind, who := state.spelling, what := basis.spelling ++ comma.spelling ++ help.spelling,
    quote := root.spelling }

def territorial (root : Cursor s) (kind : NKind) : Option Norm := do
  let owner := `autonomousAreasInState
  universally s owner [`allAreas,`quantifier]
  objectAt (← word s (owner ++ `state)) `stateNature.prcTerm ⟨"cn-prc"⟩
  let place ← word s (owner ++ `lawfulAreas)
  let source ← (place.resolve `autonomousAreas.unitsTerm).toOption
  let units ← source.origin.coordination
  guard (source.targetKey == article30.key `autonomousAreas &&
    (units.members.mapM Cursor.identity).map (List.map ObjectId.key) == some
      ["cn.category.administrative-division.autonomous-region",
       "cn.category.administrative-division.autonomous-prefecture",
       "cn.category.administrative-division.autonomous-county"] &&
    (← (← word s (owner ++ `negationOfSeparability)).binding).meaning == some (.boolean true))
  for (name,id) in [(`relation,"inseparablePartOfState"),(`separation,"territorialSeparation"),
      (`separability,"possibilityOfSeparation")] do
    guard ((← word s (owner ++ name)).identity == some (id4 id))
  simplePredication root kind

def cultural (root : Cursor s) (kind : NKind) : Option Norm := do
  let owner := `culturalFreedoms
  universally s owner [`holderScope,`languageEach,`customsEach]
  let holders ← word s (owner ++ `holders)
  objectAt holders `ethnicEquality.communityTerm (id4 "ethnicCommunities")
  let [language,customs] ← root.reflexiveRights | none
  for (branch,subject,act1,act2,coordination,objectName,freedom,facets) in [
      (language,`languageOwner,"useLanguageScript","developLanguageScript",
        Clause.Linking.unorderedAddition,"languageScript","languageScriptFreedom",["language","writing"]),
      (customs,`customsOwner,"retainCustoms","reformCustoms",
        .disjunction,"customaryPractice","customsFreedom",["custom","practice"])] do
    let referred ← word s (owner ++ subject)
    guard (branch.holder.head.id == holders.id && branch.owner.id == referred.id &&
      branch.right == id4 freedom && branch.actions == [id4 act1,id4 act2] &&
      branch.linking == coordination && branch.target == id4 objectName &&
      branch.facets == facets.map id4)
  simplePredication root kind

def equality : CheckedSentence.Binding Edition :=
  ⟨article4,reviewed2018 inputs article4 `ethnicEquality [`ethnicEquality.principle]
    .purpose principle⟩
def protection : CheckedSentence.Binding Edition :=
  ⟨article4,reviewed2018 inputs article4 `protectionAndRelations [`protectionAndRelations.responsibility]
    .duty rights⟩
def assistance : CheckedSentence.Binding Edition :=
  ⟨article4,reviewed2018 inputs article4 `minorityDevelopment [`minorityDevelopment.responsibility]
    .duty development⟩
def areas : CheckedSentence.Binding Edition :=
  ⟨article4,reviewed2018 inputs article4 `autonomousAreasInState [`autonomousAreasInState.classification]
    .definition territorial⟩
def freedoms : CheckedSentence.Binding Edition :=
  ⟨article4,reviewed2018 inputs article4 `culturalFreedoms
    [`culturalFreedoms.languageModality,`culturalFreedoms.customsModality] .right cultural⟩

#guard equality.describe.isSome
#guard protection.describe.isSome
#guard assistance.describe.isSome
#guard areas.describe.isSome
#guard freedoms.describe.isSome

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations
