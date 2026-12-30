-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»

namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCollective
open CnLawNormVerify CnLawNormVerify.ArticleAlignment CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization GeneralPrinciple EthnicRelations EconomicSystem CollectiveEconomy

private def inputs : List Author := registered_articles%

variable {db : Registry Edition} {key : ProvisionId} {s : Selected db key}

private def atName (s : Selected db key) (name : Lean.Name) : Option (Cursor s) := do
  return (← (query s name).toOption).cursor

private def art8 (key : String) : ObjectId := ⟨"cn.constitution.art8." ++ key⟩
private def art6 (key : String) : ObjectId := ⟨"cn.constitution.art6." ++ key⟩

private def checkIds (s : Selected db key) (owner : Lean.Name)
    (fields : List (Lean.Name × ObjectId)) : Option Unit := do
  for (name,expected) in fields do
    guard ((← atName s (owner ++ name)).identity == some expected)

private def qualifiedHead (node : Cursor s) (count : Nat) : Option (Cursor s) := do
  let head :: modifiers := (← node.children).reverse | none
  guard (modifiers.length == count &&
    modifiers.all (·.node.row.grammar.adjunction) &&
    !head.node.row.grammar.adjunction)
  return head

private def classified (owner : Lean.Name) (root : Cursor s) (kind : NKind) : Option Norm := do
  let subject :: comma :: rest := (← root.children) | none
  guard (comma.spelling == "，" && kind == .definition)
  let rural := owner == `ruralCooperatives
  let _ ← qualifiedHead subject (if rural then 1 else 2)
  let examples := if rural then
      [(`production,"productionCooperation"),(`supply,"supplyCooperation"),(`credit,"creditCooperation"),
        (`consumption,"consumerCooperation")]
    else [(`handicrafts,"handicrafts"),(`industry,"industry"),(`construction,"construction"),
      (`transport,"transport"),(`commerce,"commerce"),(`services,"services")]
  let nodes ← examples.mapM fun (name,id) => do
    let word ← atName s (owner ++ name)
    guard (word.identity == some (art8 id) && word.id < subject.id)
    return word.id
  guard (nodes.Pairwise (· < ·))
  let extent ← atName s (owner ++ if rural then `openExamples else `openIndustries)
  let universal ← atName s (owner ++ if rural then `allForms else `quantified)
  guard ((← extent.binding).meaning == some (.boolean true) &&
    (← universal.binding).meaning == some (.quantifier .universal))
  checkIds s owner [(`category,art6 "collectiveOwnershipByWorkers"),
    (if rural then `ways else `urbanWays,art8 "cooperativeForms"),
    (if rural then `cooperationCharacter else `urbanCooperation,art8 "cooperationCharacter"),
    (if rural then `ownersAsGroup else `urbanWorkers,art6 "workingPeople"),
    (if rural then `collectiveCharacter else `urbanCollective,art6 "collectiveOwner"),
    (if rural then `economicCategoryHead else `urbanClassHead,art6 "economicDomain")]
  let what ← if rural then do
      checkIds s owner [(`forms,art8 "ruralCooperativeEconomy"),(`ruralContext,art8 "ruralContext")]
      let [copula,category,_] := rest | none
      guard (copula.spelling == "是")
      pure (copula.spelling ++ category.spelling)
    else do
      checkIds s owner [(`form,art8 "urbanCooperativeEconomy"),(`urban,art8 "urbanArea"),
        (`industryDomain,art8 "industryDomain")]
      let [pred,_] := rest | none
      let form ← atName s `urbanCooperatives.form
      let category ← atName s `urbanCooperatives.category
      let features ← [`urban,`industryDomain,`urbanWays,`urbanCooperation].mapM
        (fun name => atName s (owner ++ name))
      let evaluate := fun evidence => (pred.assessClassification form category evidence).toOption
      guard (evaluate (fun _ target => if target.id == form.id then .established else .negated) ==
        some (.established, some (art6 "collectiveOwnershipByWorkers")))
      for missing in features do
        for value in [FactStatus.undetermined,.negated] do
          guard (evaluate (fun feature _ => if feature.id == missing.id then value else .established) ==
            some (value, none))
      guard ((pred.assessClassification category form (fun _ _ => .established)).toOption.isNone)
      let [q,copula,_] ← pred.children | none
      guard (q.spelling == "都" && copula.spelling == "是")
      pure pred.spelling
  let who := subject.spelling
  let quote := s.record.site.source.quotation
  guard (who ++ "，" ++ what ++ "。" == quote)
  return { kind,who,what,quote }

private def organization (root : Cursor s) (region : String) : Option Unit := do
  let [area,collective,economy,org] ← root.children | none
  guard ([area,collective,economy,org].map Cursor.spelling == [region,"集体","经济","组织"] &&
    [area,collective,economy].all (·.node.row.grammar.dependency == some .compound))

private def bounded (root : Cursor s) (kind : NKind) : Option Norm := do
  let [subject,comma,predicate,stop] ← root.children | none
  let [modal,activities] ← predicate.children | none
  guard (modal.id == (← atName s `boundedRuralRights.modality).id)
  let [scope,_] ← activities.children | none
  let owner := `boundedRuralRights
  checkIds s owner [(`participates,art8 "participatesInRuralCollective"),
    (`participatingOrganization,art8 "ruralCollectiveEconomicOrganization"),
    (`holder,art8 "participatingRuralWorker"),(`statutoryScope,art8 "statutoryActivityScope"),
    (`scopeLaw,art8 "applicableScopeLaw"),(`scopePrescription,art8 "prescribedScope"),
    (`operate,art8 "householdOperation"),(`raise,art8 "raiseRetainedLivestock")]
  let org ← atName s `boundedRuralRights.participatingOrganization
  organization (← org.parent?) "农村"
  let pairs := [(`operate,["retainedPlot","retainedHill","householdSideline"]),
    (`raise,["retainedLivestock"])]
  for (verb,expected) in pairs do
    let action ← atName s (owner ++ verb)
    let frame ← action.predication.toOption
    let targets ← frame.targets.toOption
    guard (frame.subject.id == subject.id && targets.length == expected.length &&
      (frame.modal.map (·.id)) == some modal.id && frame.modality == some kind)
    for t in targets, id in expected do
      let demand ← (t.scopedDemand (1 : Nat)).toOption
      let keys := [demand.participation,demand.prescription,demand.application]
      let yes := keys.map fun k => (k,FactStatus.established)
      guard (demand.evaluate yes == .established)
      for k in keys do
        let rest := yes.filter (·.1 != k)
        guard (demand.evaluate rest == .undetermined &&
          demand.evaluate ((k,.negated) :: rest) == .negated &&
          demand.evaluate ((k,.established) :: yes) == .undetermined &&
          demand.evaluate (({k with instanceId := 2},.established) :: rest) == .undetermined)
      for other in targets do
        if t.member.id != other.member.id then
          let peer ← (other.scopedDemand (1 : Nat)).toOption
          guard (peer.evaluate yes == .undetermined)
      let member ← t.member.nominalHead.toOption
      guard (member.identity == some (art8 id) && t.modifiers.map (·.id) == [scope.id])
      for value in [FactStatus.established,.undetermined,.negated] do
        guard (t.evaluate .established (fun _ _ _ => value.and .established) == value)
        let observe := fun (q a o : Cursor s) =>
          if q.id == scope.id && a.id == action.id && o.id == t.member.id then value else .undetermined
        guard (t.evaluate .established observe == value &&
          t.evaluate value (fun _ _ _ => .established) == value)
  let who := subject.spelling
  let what := predicate.spelling
  let quote := s.record.site.source.quotation
  guard (kind == .right && comma.spelling == "，" && stop.spelling == "。" &&
    who ++ "，" ++ what ++ "。" == quote)
  return { kind,who,what,cond := [scope.spelling],quote }

private def protect (root : Cursor s) (kind : NKind) : Option Norm := do
  let [state,predicate,_] ← root.children | none
  let [first,comma,second] ← predicate.children | none
  let [_,object] ← first.children | none
  let [organizations,lawful,_] ← object.children | none
  let pair ← qualifiedHead object 2
  let [_,conjunction,interest] ← pair.children | none
  let [actions,goal] ← second.children | none
  let [_,_,guide,_,help] ← actions.children | none
  let [domain,_] ← goal.children | none
  let [collective,economy,_] ← domain.children | none
  let [org,_] ← organizations.children | none
  organization org "城乡"
  guard ((← state.objectId.toOption) == ⟨"cn-prc"⟩ && kind == .duty &&
    comma.spelling == "，" && conjunction.spelling == "和" &&
    [interest,second,guide,help].all (·.node.row.grammar.dependency == some .conj) &&
    domain.node.row.grammar.dependency == some .nmod &&
    collective.node.row.grammar.dependency == some .compound &&
    collective.identity == some (art6 "collectiveOwnershipByWorkers") &&
    economy.identity == some (art6 "economicDomain"))
  let owner := `protectAndSupport
  checkIds s owner [(`organizations,art8 "urbanAndRuralCollectiveOrganizations"),
    (`protectedCollective,art6 "collectiveOwnershipByWorkers"),
    (`protectedEconomicDomain,art6 "economicDomain"),(`lawful,art8 "lawfulRightsAndInterests"),
    (`protect,art8 "protectCollectiveOrganizations"),(`development,art8 "collectiveEconomicDevelopment"),
    (`encourage,art8 "encourageDevelopment"),(`guide,art8 "guideDevelopment"),(`assist,art8 "assistDevelopment")]
  let protection ← (← atName s `protectAndSupport.protect).predication.toOption
  let targets ← protection.targets.toOption
  guard (targets.map (·.member.identity) ==
    [some (art8 "protectedRights"),some (art8 "protectedInterests")])
  for t in targets do
    guard (t.modifiers.map (·.id) == [organizations.id,lawful.id])
    for value in [FactStatus.negated,.undetermined] do
      guard (t.evaluate .established (fun q _ _ =>
        if q.id == organizations.id then value else .established) == value)
    for other in targets do
      guard (other.evaluate .established (fun q _ o =>
        if q.id == lawful.id && o.id != t.member.id then .undetermined else .established) ==
          (if other.member.id == t.member.id then .established else .undetermined))
  for verb in [`encourage,`guide,`assist] do
    let frame ← (← atName s (owner ++ verb)).predication.toOption
    guard (frame.object.id == goal.id && frame.subject.id == state.id)
  simplePredication root kind

def rural : CheckedSentence.Binding Edition :=
  ⟨article8,reviewed2018 inputs article8 `ruralCooperatives [`ruralCooperatives.classification]
    .definition (classified `ruralCooperatives)⟩
def urban : CheckedSentence.Binding Edition :=
  ⟨article8,reviewed2018 inputs article8 `urbanCooperatives [`urbanCooperatives.classification]
    .definition (classified `urbanCooperatives)⟩
def rights : CheckedSentence.Binding Edition :=
  ⟨article8,reviewed2018 inputs article8 `boundedRuralRights
    [`boundedRuralRights.modality] .right bounded⟩
def protection : CheckedSentence.Binding Edition :=
  ⟨article8,reviewed2018 inputs article8 `protectAndSupport [`protectAndSupport.responsibility] .duty protect⟩

#guard rural.describe.isSome
#guard urban.describe.isSome
#guard rights.describe.isSome
#guard protection.describe.isSome

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCollective
