-- @audit-support
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Kernel.Syntax.Tree.ControlledPower
import CnLaw.Kernel.Syntax.Tree.ClassifiedDuty
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

/-! Shared tests for exact land and property source scopes, relative duties,
    and authorization/exercise/compensation. Author modules do not import this test support. -/
namespace CnLaw.Semantics.Constitution.Tests.PropertyAndExerciseScope
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution GeneralPrinciple EthnicRelations EconomicSystem CollectiveEconomy Land PrivateProperty
open CnLaw.Semantics.Constitution.Tests.Sources
private def inputLaws := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article4,article6,article8,article10,PublicProperty.article12,article13]
private def truth : List FactStatus := [.established,.negated,.undetermined]

def qualifiedTransfer10 (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article10]).toOption
  let s ← (db.atEdition (article10.key `prohibitLandTransfer) e).toOption
  let q ← (query s `prohibitLandTransfer).toOption
  let c ← q.conductCase.toOption
  let actor : ObjectId := ⟨"actor"⟩
  let parcel : ObjectId := ⟨"land"⟩
  let keys := c.demands 1 actor parcel
  let act ← keys.lookup `prohibitLandTransfer.transfer
  let bad ← keys.lookup `prohibitLandTransfer.unlawful
  let .relation who verb obj := act.role | none
  guard (actor == who && parcel == obj &&
    bad.role == .qualifiedRelation actor verb ⟨"cn.constitution.art10.unlawfulTransfer"⟩ parcel &&
    bad.occurrence != act.occurrence)
  let base := keys.filterMap fun (n,k) => if k == bad || k == act then none
    else some (k,if n == `prohibitLandTransfer.person then FactStatus.established else .negated)
  let status := fun a b => c.evaluate 1 actor (some parcel) ((act,a)::(bad,b)::base)
  guard (truth.all fun a => truth.all fun b => status a b == a.and b)
  for field in [`prohibitLandTransfer.encroach,`prohibitLandTransfer.sell] ++
      (if e == .enacted1982 then [`prohibitLandTransfer.rental] else []) do
    let another ← keys.lookup field
    let other := base.map fun (k,v) => (k, if k == another then FactStatus.established else v)
    guard (c.evaluate 1 actor (some parcel) ((bad,.negated)::other) == .established)
  let wrong := [{bad with instanceId := 2},
    {bad with role := .qualifiedRelation parcel verb ⟨"cn.constitution.art10.unlawfulTransfer"⟩ parcel},
    {bad with role := .qualifiedRelation actor verb ⟨"cn.constitution.art10.unlawfulTransfer"⟩ actor},
    {bad with role := .qualifiedRelation actor actor ⟨"cn.constitution.art10.unlawfulTransfer"⟩ parcel}]
  return wrong.all fun k => c.evaluate 1 actor (some parcel)
    ((k,.established)::(act,.established)::base) == .undetermined

def protected13 (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor inputLaws).toOption
  let s ← (db.atEdition (article13.key `protectInheritance) e).toOption
  let h ← (query s `protectInheritance.protectAction).toOption
  let p ← h.cursor.predication.toOption
  let ts ← p.targets.toOption
  let modern := [Edition.amended2004,.amended2018].contains e
  let actor : ObjectId := ⟨"cn-prc"⟩
  let holder : ObjectId := ⟨"holder"⟩
  let item : ObjectId := ⟨"item"⟩
  guard (ts.length == if modern then 2 else 1)
  for t in ts do
    let d ← (t.statutoryDemand 1 holder item).toOption
    let .association _ target _ := d.subjectMatter.role | none
    let property := target == ⟨"cn.constitution.art13.privatePropertyRight"⟩
    guard (d.principal == actor && d.authority.role == .applicability
      ⟨"cn.constitution.art13.statuteForProtectedClaims"⟩ (some (.named ⟨"cn.constitution.art13.protectionLegalBasis"⟩))
      ⟨"cn.constitution.art13.protectCitizensClaims"⟩ holder item)
    let [citizen] := d.restrictions.filter (·.role == .association holder ⟨"cn.constitution.citizen"⟩ item) | none
    let assets := d.restrictions.filter (·.role == .association holder
      ⟨"cn.constitution.art13.privatePropertyOfCitizens"⟩ item)
    guard (d.restrictions.length == assets.length + 1 && assets.length == if !modern || property then 1 else 0)
    guard (truth.all fun c => truth.all fun a => truth.all fun b => truth.all fun r =>
      let facts := [(citizen,c),(d.authority,b),(d.subjectMatter,r)] ++ assets.map (·,a)
      d.evaluate actor facts == (c.and b).and (if !modern || property then a.and r else r))
    let good := ((d.subjectMatter :: d.restrictions).map (·,FactStatus.established))
    guard (d.evaluate holder ((d.authority,.established)::good) == .negated)
    for (event,who,obj) in [(2,holder,item),(1,actor,item),(1,holder,actor)] do
      let wrong ← (t.statutoryDemand event who obj).toOption
      guard (d.evaluate actor ((wrong.authority,.established)::good) == .undetermined)
  return true

def landOwnership10 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputLaws).toOption
  let city ← (db.atEdition (article10.key `urbanLand) e).toOption
  let q ← (query city `urbanLand).toOption
  let plan ← (interpret q).toOption
  let [subject,predicate,_] ← q.cursor.children | none
  let [holding,object] ← predicate.children | none
  let owner ← object.nominalModifier .nmod |>.toOption
  let head ← object.nominalHead.toOption
  guard (subject.node.row.grammar.dependency == some .nsubj && predicate.modality == some .definition &&
    holding.identity == some ⟨"cn.constitution.art10.urbanLandHolding"⟩ &&
    owner.any (fun c => c.identity == some ⟨"cn-prc"⟩) &&
    head.identity == some ⟨"cn.constitution.art10.stateLandOwnership"⟩ &&
    truth.all (fun area => truth.all (fun parcel => plan.evaluate (fun field =>
      if field == `urbanLand.city then area else if field == `urbanLand.land then parcel else .undetermined) ==
        area.and parcel)))
  let s ← (db.atEdition (article10.key `collectiveLand) e).toOption
  let root := (← (query s `collectiveLand).toOption).cursor
  let [first,semi,second,_] ← root.children | none
  let r ← (query s `collectiveLand.rural).toOption
  let l ← (query s `collectiveLand.listed).toOption
  guard (first.id == r.id && second.id == l.id && semi.spelling == "；" &&
    first.node.row.use == .independent && second.node.row.use == .independent)
  let [ruralSub,_,exception,_,ruralPredicate] ← first.children | none
  let [_,_,listedPredicate] ← second.children | none
  let ruralOwners ← ruralPredicate.children |>.bind List.getLast?
  let listedOwners ← listedPredicate.children |>.bind List.getLast?
  guard (exception.node.row.use == .exception &&
    ruralSub.node.row.grammar.dependency == some .nsubj &&
    (← ruralOwners.nominalHead.toOption).identity == (← listedOwners.nominalHead.toOption).identity)
  let rp ← (interpret r).toOption
  let lp ← (interpret l).toOption
  guard (truth.all fun a => truth.all fun b => truth.all fun land =>
    truth.all fun law => truth.all fun title =>
      rp.evaluate (fun k => if k == `collectiveLand.ruralArea then a else if k == `collectiveLand.suburbIdentity then b
        else if k == `collectiveLand.ruralLand then land else if k == `collectiveLand.exceptionProvision then law
        else if k == `collectiveLand.exceptionOwnership then title else .undetermined)
      == (a.or b).and (land.and ((law.and title).not)))
  return truth.all fun a => truth.all fun b => truth.all fun c =>
    lp.evaluate (fun k => if k == `collectiveLand.homestead then a else if k == `collectiveLand.reservedPlot then b
      else if k == `collectiveLand.reservedHill then c else .undetermined) == a.or (b.or c)
  ).getD false

def landUse10 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputLaws).toOption
  let s ← (db.atEdition (article10.key `useLandReasonably) e).toOption
  let h ← (query s `useLandReasonably).toOption
  let [subject,predicate,_] ← h.cursor.children | none
  let [anyone,relative,users] ← subject.children | none
  let (marker,group) ← subject.universalGroupWithMarker
  let organization ← (query s `useLandReasonably.organization).toOption
  let individual ← (query s `useLandReasonably.person).toOption
  let members ← subject.nominalSelections.toOption
  guard (marker.id == anyone.id && group.members.map (·.id) == [organization.id,individual.id] &&
    group.modifiers.map (·.id) == [relative.id] &&
    members.map (·.member.id) == [organization.id,individual.id] &&
    members.all (fun member => !member.collective && member.shared.map (·.id) == [relative.id]) &&
    group.members.all (fun member => (group.modifiersFor member).map (List.map (·.id)) == some [relative.id]))
  -- Corrupt only typed source roles (never the printed text): a wrong
  -- quantifier, a competing head, an unmatched case, an unmarked group,
  -- or wrong nested category cannot supply the same quantified membership.
  for fault in [0,1,2,3,4,5] do
    let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if fault == 0 && i == anyone.id then
        {row with grammar := {row.grammar with dependency := some .advmod}}
      else if fault == 1 && i == relative.id then
        {row with grammar := {row.grammar with category := .lex .NOUN,dependency := none,adjunction := false}}
      else if fault == 2 && i == relative.id then
        {row with grammar := {row.grammar with category := .lex .PART,dependency := some .case,adjunction := false}}
      else if fault == 3 && i == users.id then {row with group := none}
      else if fault == 4 && i == users.id then
        {row with grammar := {row.grammar with category := .lex .VERB}}
      else if fault == 5 && i == relative.id then
        {row with grammar := {row.grammar with distribution := .collective}}
      else row
    let tree ← certify rows
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    let replacement (k : ProvisionId) (ed : Edition) : Except Failure (Record Label Bindings) :=
      if k == article10.key `useLandReasonably && ed == e then .ok ⟨s.record.site,tree⟩ else db.record k ed
    let changed : Registry Edition := {db with record := replacement}
    let selected ← (changed.atEdition (article10.key `useLandReasonably) e).toOption
    let changedSubject ← Cursor.at? selected subject.id
    if fault == 5 then
      let (actualMarker,actualGroup) ← changedSubject.universalGroupWithMarker
      guard (actualMarker.id == anyone.id &&
        actualGroup.members.map (·.id) == [organization.id,individual.id] &&
        actualGroup.modifiers.map (·.id) == [relative.id] &&
        actualGroup.members.all (fun member => (actualGroup.modifiersFor member).map (List.map (·.id)) == some []))
    else
      guard (changedSubject.universalGroupWithMarker.isNone)
  let [modal,manner,verb,object] ← predicate.children | none
  let [used,parcel,_] ← relative.children | none
  let [degree,_] ← manner.children | none
  let frame ← verb.predication.toOption
  let r ← frame.relativeDuty.toOption
  let [org,person] := r.duty.classes | none
  let [how] := r.manner | none
  guard (how.id == manner.id && r.verb.id == used.id)
  let actor : ObjectId := ⟨"actor"⟩
  let item : ObjectId := ⟨"parcel"⟩
  let use := r.useKey 1 actor item
  let a := org.demand 1 actor
  let b := person.demand 1 actor
  guard (truth.all fun u => truth.all fun o => truth.all fun p =>
    r.status 1 actor item [(use,u),(a,o),(b,p)] == u.and (o.or p))
  guard ([r.useKey 2 actor item,r.useKey 1 item actor,r.useKey 1 actor actor].all fun other =>
    r.status 1 actor item [(a,.established),(other,.established)] == .undetermined)
  guard (r.status 1 actor item [(a,.established),(use,.established),(use,.established)] == .undetermined)
  let plan ← (interpret h).toOption
  guard (frame.modality == some .duty && frame.subject.id == subject.id && frame.object.id == object.id &&
    (← anyone.binding).meaning == some (.quantifier .universal) &&
    relative.node.row.grammar.distribution == .distributive &&
    relative.node.row.grammar.dependency == some .acl && users.node.row.group == some .any &&
    relative.node.row.input.isSome && used.identity == some ⟨"cn.constitution.art10.usesLand"⟩ &&
    (← parcel.objectId.toOption) == (← object.objectId.toOption) &&
    modal.modality == some .duty && manner.node.row.grammar.dependency == some .advmod &&
    degree.identity == some ⟨"cn.constitution.art10.reasonableLandUse"⟩ &&
    !plan.inputs.contains `useLandReasonably.reasonable)
  return truth.all fun used => truth.all fun organization => truth.all fun person =>
    plan.evaluate (fun k => if k == `useLandReasonably.uses then used else if k == `useLandReasonably.organization then organization
      else if k == `useLandReasonably.person then person else .undetermined) == used.and (organization.or person)
  ).getD false


def propertyRights13 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputLaws).toOption
  let modern := [Edition.amended2004,.amended2018].contains e
  let old := db.atEdition (article13.key `protectListedOwnership) e
  let new := db.atEdition (article13.key `privatePropertyRight) e
  guard (old.toOption.isSome == !modern && new.toOption.isSome == modern)
  if let .ok s := old then
    let q ← (query s `protectListedOwnership).toOption
    let [state,predicate,_] ← q.cursor.children | none
    let [protect,object] ← predicate.children | none
    let [assets,ownership] ← object.children | none
    let [citizen,lawful,classes,particle] ← assets.children | none
    let p ← protect.predication.toOption
    let group ← classes.coordination
    let projected ← assets.projectedGroup
    let .occurrence actual ← particle.termTarget.toOption | none
    guard (actual.id == ownership.id && actual.id != protect.id &&
      projected.members.map (·.id) == group.members.map (·.id) &&
      projected.members.all (fun member => (projected.modifiersFor member).map (List.map (·.id)) ==
        some [citizen.id,lawful.id]) && (projected.modifiersFor ownership).isNone)
    -- A syntactically valid term elsewhere is not a case attachment to
    -- the actual governing nominal. Preserve text, edition and source.
    for wrong in [`protectListedOwnership.protectionKind,`protectListedOwnership.income,
        `protectListedOwnership.lawfulAsset] do
      let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
        if i == particle.id then {row with grammar := {row.grammar with references := [.term wrong]}}
        else row
      let tree ← certify rows
      guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
      let replacement (k : ProvisionId) (ed : Edition) : Except Failure (Record Label Bindings) :=
        if k == article13.key `protectListedOwnership && ed == e then .ok ⟨s.record.site,tree⟩ else db.record k ed
      let changed : Registry Edition := {db with record := replacement}
      let selected ← (changed.atEdition (article13.key `protectListedOwnership) e).toOption
      let changedAssets ← Cursor.at? selected assets.id
      guard changedAssets.projectedGroup.isNone
    let [income,savings,house,other] := group.members | none
    let [openCat,lawfulAgain,domain] ← other.children | none
    let law1 ← lawful.nominalHead.toOption
    guard (p.modality == some .duty && p.subject.id == state.id && p.object.id == object.id &&
      ownership.identity == some ⟨"cn.constitution.art13.historicalOwnership"⟩ &&
      citizen.node.row.grammar.distribution == .distributive && lawful.node.row.grammar.distribution == .distributive &&
      law1.identity == lawfulAgain.identity && [income,savings,house,openCat].all (·.identity.isSome) &&
      domain.objectId.toOption == some ⟨"cn.constitution.art12.propertyDomain"⟩)
  if let .ok s := new then
    let q ← (query s `privatePropertyRight).toOption
    let plan ← (interpret q).toOption
    let [subject,predicate,_] ← q.cursor.children | none
    let [citizen,lawful,property] ← subject.children | none
    let [negation,violence] ← predicate.children | none
    let [_,action] ← violence.children | none
    guard (predicate.modality == some .right && subject.node.row.grammar.dependency == some .nsubj &&
      citizen.node.row.grammar.dependency == some .nmod && lawful.node.row.grammar.dependency == some .amod &&
      (← property.nominalHead.toOption).identity == some ⟨"cn.constitution.art13.privatePropertyOfCitizens"⟩ &&
      negation.operation.toOption == some .booleanComplement &&
      action.identity == some ⟨"cn.constitution.art13.privatePropertyInfringement"⟩ &&
      truth.all fun c => truth.all fun l => truth.all fun p =>
        plan.evaluate (fun field => if field == `privatePropertyRight.citizenScope then c else if field == `privatePropertyRight.lawfulness then l
          else if field == `privatePropertyRight.privateCharacter then p else .undetermined) == c.and (l.and p))
  let s ← (db.atEdition (article13.key `protectInheritance) e).toOption
  let root := (← (query s `protectInheritance).toOption).cursor
  let [state,predicate,_] ← root.children | none
  let [law,action,obj] ← predicate.children | none
  let [citizen,rights] ← obj.children | none
  let frame ← action.predication.toOption
  let targets ← frame.targets.toOption
  let heads ← targets.mapM (fun t => t.member.nominalHead.toOption)
  let expected : List ObjectId := if modern then [⟨"cn.constitution.art13.privatePropertyRight"⟩,⟨"cn.constitution.art13.inheritanceRight"⟩]
    else [⟨"cn.constitution.art13.inheritanceRight"⟩]
  guard (frame.modality == some .duty && frame.subject.id == state.id &&
    frame.object.id == obj.id && law.node.row.grammar.distribution == .distributive &&
    citizen.node.row.grammar.distribution == .distributive &&
    heads.mapM Cursor.identity == some expected &&
    targets.all (fun t => t.modifiers.any (·.id == law.id)) &&
    rights.node.row.grammar.category == .lex .NOUN)
  if modern then
    let [first,_,second] ← rights.children | none
    let privateModifier := (← (query s `protectInheritance.currentPrivateCharacter).toOption).cursor
    guard (first.node.start ≤ privateModifier.id && privateModifier.id ≤ first.id &&
      !(second.node.start ≤ privateModifier.id && privateModifier.id ≤ second.id))
  else
    let [restriction,inheritance] ← rights.children | none
    guard (restriction.node.row.grammar.dependency == some .nmod &&
      (← inheritance.nominalHead.toOption).identity == some ⟨"cn.constitution.art13.inheritanceRight"⟩)
  return true).getD false

def permits (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputLaws).toOption
  let selected := db.atEdition (article10.key `transferLandUse) e
  if e == .enacted1982 then return selected.toOption.isNone
  let s ← selected.toOption
  let h ← (query s `transferLandUse).toOption
  let p ← h.cursor.themePermission.toOption
  guard (p.category == ⟨"cn.constitution.art10.landUseRight"⟩ &&
    p.operation == ⟨"cn.constitution.art10.transferLandUseRight"⟩)
  let a : ObjectId := ⟨"holder"⟩
  let i : ObjectId := ⟨"right"⟩
  let legal := p.authority 1 a i
  let owner := p.holding 1 a i
  guard (truth.all fun l => truth.all fun o => p.status 1 a i [(legal,l),(owner,o)] == o.and l)
  return [p.authority 2 a i,p.authority 1 i i,p.authority 1 a a].all fun k =>
    p.status 1 a i [(owner,.established),(k,.established)] == .undetermined
  ).getD false

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution GeneralPrinciple EthnicRelations EconomicSystem CollectiveEconomy Land PrivateProperty
open CnLaw.Semantics.Constitution.Tests.Sources
def sources10and13 := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article4,article6,article8,article10,article13]
private def states10and13 : List FactStatus := [.established,.negated,.undetermined]
private def modern10and13 (e : Edition) := [Edition.amended2004,.amended2018].contains e
private def id10and13 (land : Bool) (name : String) := ObjectId.ofString ((if land then "cn.constitution.art10." else "cn.constitution.art13.") ++ name)
def exercise10and13 (e : Edition) (land : Bool) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor sources10and13).toOption
  let owner := if land then `acquireLand else `acquirePrivateProperty
  let article := if land then article10 else article13
  let key := article.key owner
  let choice := db.atEdition key e
  if !land && !modern10and13 e then return choice.toOption.isNone
  let s ← choice.toOption
  let root := (← (query s owner).toOption).cursor
  let [state,predicate,stop] ← root.children | none
  let branch ← if land then some predicate else
    (predicate.children.bind fun c => c.head?)
  let p ← branch.controlledPower.toOption
  let id := id10and13 land
  let expected := if land && !modern10and13 e then [id "requisition"]
    else [id "expropriation",id "requisition"]
  let refState ← (state.resolve `protectionAndRelations.stateActorTerm).toOption
  let theme ← p.theme.nominalHead.toOption
  let some goal ← (p.purpose.nominalModifier .nmod).toOption | none
  let some qualifier ← (goal.nominalModifier .amod).toOption | none
  let some law ← (p.basis.nominalModifier .nmod).toOption | none
  guard (p.subject.id == state.id && p.modal.modality == some .power &&
    refState.target.edition == e && refState.targetKey == article4.key `protectionAndRelations &&
    stop.spelling == "。" && p.modes.mapM Cursor.identity == some expected &&
    p.purpose.spelling == "公共利益的需要" && qualifier.identity == some (id10and13 true "publicCharacter") &&
    (← goal.nominalHead.toOption).identity == some (id10and13 true "publicInterest") &&
    (← p.purpose.nominalHead.toOption).identity == some (id "publicInterestNeed") &&
    law.identity == some (id (if land then "applicableAcquisitionLaw" else "statuteForAcquisition")) &&
    theme.objectId.toOption == some (id (if land then "land" else "privatePropertyOfCitizens")) &&
    p.consequence.isSome == modern10and13 e)
  if let some c := p.consequence then
    guard (c.kind == .duty && c.marker.spelling == "并" && c.action.spelling == "给予" &&
      c.target.spelling == "补偿" &&
      c.action.identity == some (id (if land then "provideCompensation" else "grantCompensation")))
  let actor : ObjectId := ⟨"cn-prc"⟩
  let property : ObjectId := ⟨"actual.asset.a"⟩
  let rightOwner : ObjectId := ⟨"actual.owner.a"⟩
  let wrongItem : ObjectId := ⟨"actual.asset.b"⟩
  let wrongOwner : ObjectId := ⟨"actual.owner.b"⟩
  let unknownMode : ObjectId := ⟨"actual.action.unlisted"⟩
  guard ((p.demands (⟨9,actor,property,(if land then none else some rightOwner),unknownMode⟩ : ExerciseInstance Nat)).toOption.isNone)
  for mode in expected do
    let observedCase : ExerciseInstance Nat := ⟨9,actor,property,(if land then none else some rightOwner),mode⟩
    let d ← (p.demands observedCase).toOption
    let keys := [d.scope,d.purpose,d.authority,d.allowed] ++ d.qualifications
    guard (d.qualifications.length == (if land then 1 else 3) && keys.Nodup &&
      d.fulfillment.isSome == modern10and13 e &&
      keys.all (fun k => k.site == s.record.site && k.instanceId == observedCase) &&
      d.allowed.occurrence != d.performed.occurrence &&
      d.performed.role == .relation actor mode property && d.allowed.role == d.performed.role)
    if !land then guard ((p.demands {observedCase with owner := none}).toOption.isNone)
    let good : Observations (ExerciseInstance Nat) := keys.map fun k => (k,.established)
    let absent := d.evaluate good
    guard (absent.authorized == .established && absent.exercised == .undetermined &&
      absent.due == (if modern10and13 e then some .undetermined else none) &&
      absent.fulfilled == absent.due)
    for k in keys do
      let rest := good.filter (·.1 != k)
      guard ((d.evaluate rest).authorized == .undetermined &&
        (d.evaluate ((k,.negated)::rest)).authorized == .negated &&
        (d.evaluate ((k,.established)::good)).authorized == .undetermined &&
        (d.evaluate (({k with instanceId := {observedCase with event := 10}},.established)::rest)).authorized == .undetermined &&
        (d.evaluate (({k with instanceId := {observedCase with item := wrongItem}},.established)::rest)).authorized == .undetermined &&
        (d.evaluate (({k with instanceId := {observedCase with actor := wrongOwner}},.established)::rest)).authorized == .undetermined)
      if !land then guard ((d.evaluate (({k with instanceId := {observedCase with owner := some wrongOwner}},.established)::rest)).authorized == .undetermined)
    guard (states10and13.all fun authorizationEvidence => states10and13.all fun performed =>
      states10and13.all fun fulfill =>
        let facts : Observations (ExerciseInstance Nat) :=
          ((d.scope,authorizationEvidence)::(good.filter (·.1 != d.scope))) ++ [(d.performed,performed)] ++
          (d.fulfillment.map (fun q => [(q,fulfill)])).getD []
        let actual := d.evaluate facts
        actual.authorized == authorizationEvidence &&
        actual.exercised == authorizationEvidence.and performed &&
        actual.due == (if modern10and13 e then some (authorizationEvidence.and performed) else none) &&
        actual.fulfilled == (if modern10and13 e then some fulfill else none))
    let wrong := {d.performed with instanceId := {observedCase with item := wrongItem}}
    guard ((d.evaluate ((wrong,.established)::good)).exercised == .undetermined)
    for alternate in expected do
      if alternate != mode then
        let other ← (p.demands {observedCase with mode := alternate}).toOption
        guard ((d.evaluate ((other.performed,.established)::good)).exercised == .undetermined)
  return true).getD false
end CnLaw.Semantics.Constitution.Tests.PropertyAndExerciseScope
