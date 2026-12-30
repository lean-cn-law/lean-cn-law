import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Audit

namespace SharedAdjunctNativeNested
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel CnLaw.Organization CnLaw.Objects

private def archive {E : Type} [DecidableEq E] (articles : List (Article E Label Bindings))
    (ref : E → Option CnLaw.Edition.Reference) (editions : List E)
    (printed : ProvisionId → E → Option (ArticleId × String × String)) : Option (Registry E) := do
  let pin := fun (id : ProvisionId) (e : E) => do
    let edition ← ref e
    let (number,paragraph,text) ← printed id e
    return (⟨id,⟨"fixture","fixture-digest",number,[← paragraph.toNat?]⟩,.paragraph paragraph,
      LawSource.SourceText.inEdition edition number paragraph text⟩ : Site)
  (registry ref (fun id r => do
    let e ← editions.find? (fun e => ref e == some r)
    pin id e) pin articles).toOption

private def field {E : Type} {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (name : Lean.Name) : Option (Cursor s) := (query s name).toOption.map (·.cursor)

private def edit {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (change : Nat → Row Label Bindings → Row Label Bindings) : Option (Registry E) := do
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) => change i row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text)
  let replace (k : ProvisionId) (atEdition : E) : Except Failure (Record Label Bindings) :=
    if k == key && atEdition == s.edition then .ok ⟨s.record.site,tree⟩ else db.record k atEdition
  return {db with record := replace}

namespace Local
edition_family for registered "native-shared-nested-controls" titled "Synthetic role and enumeration controls" where
  enacted ("2020-01-01", 20200101)

formalized_article nestedPredicateConditionsFixture retained_from .enacted2020 where
  | S nestedWork source 937 "1" model supportRule
    | NOUN .nsubj condition actor
      | NOUN "state" => model actor : ObjectId := ⟨"fixture.state"⟩ => { explanation := "Actual normative actor." }
    | VERB
      | ADP .adjunction .obl
        | ADP "for", { explanation := "Actual target of support." }
        | NOUN .obl
          | NOUN .nmod
            | VERB .adjunction .acl condition engages
              | VERB "engaged" => model engages : ObjectId := ⟨"fixture.engaged"⟩ => { explanation := "Actual activity relation." }
              | NOUN "field" .obj => model field : ObjectId := ⟨"fixture.field"⟩ => { explanation := "Actual field." }
            | NOUN "person" => model person : ObjectId := ⟨"fixture.person"⟩ => { explanation := "Actual owner." }
          | ADJ .adjunction .amod condition useful
            | ADP .adjunction .obl
              | ADP "to", { explanation := "Actual beneficiary." }
              | NOUN "people" .obl => model people : ObjectId := ⟨"fixture.people"⟩ => { explanation := "Actual beneficiary." }
            | ADJ "useful" => model useful : ObjectId := ⟨"fixture.useful"⟩ => { explanation := "Actual benefit relation." }
          | NOUN "work" => model work : ObjectId := ⟨"fixture.work"⟩ => { explanation := "Actual support target." }
      | VERB "support" => model duty : NKind := .duty => { explanation := "Actual normative effect." }
      | NOUN .obj
        | NOUN "encourage" => model encourage : ObjectId := ⟨"fixture.encourage"⟩ => { explanation := "Actual measure." }
        | CCONJ "and", { explanation := "Separate measures." }
        | NOUN "assist" .conj => model assist : ObjectId := ⟨"fixture.assist"⟩ => { explanation := "Actual measure." }

formalized_article quantifiedGroupFixture retained_from .enacted2020 where
  | S quantifiedGroup source 938 "1" model frame
    | NOUN .nsubj
      | DET "any" => model scope : ScopeQuantifier := .universal => { explanation := "Quantifies the actual group." }
      | NOUN .any
        | NOUN "first" => model first : ObjectId := ⟨"fixture.quantifiedFirst"⟩ => { explanation := "First subject category." }
        | CCONJ "or", { explanation := "Alternative categories." }
        | NOUN "second" .conj => model second : ObjectId := ⟨"fixture.quantifiedSecond"⟩ => { explanation := "Second subject category." }
    | VERB "act" => model act : ObjectId := ⟨"fixture.quantifiedAction"⟩ => { explanation := "Actual action." }

formalized_article nestedMemberConditionsFixture retained_from .enacted2020 where
  | S fieldWork source 939 "1" model rule
    | NOUN .nsubj condition state
      | NOUN "state" => model state : ObjectId := ⟨"fixture.state"⟩ => { explanation := "Actual normative actor." }
    | VERB
      | ADP .adjunction .obl
        | ADP "for", { explanation := "Target of support." }
        | NOUN .obl
          | NOUN .nmod
            | VERB .adjunction .acl
              | VERB "engaged" => model engages : ObjectId := ⟨"fixture.engaged"⟩ => { explanation := "Actual activity relation." }
              | NOUN .obj .any
                | NOUN "science" => model science : ObjectId := ⟨"fixture.science"⟩ => { explanation := "Actual alternative field." }
                | CCONJ "or", { explanation := "Alternative scope." }
                | NOUN "art" .conj => model art : ObjectId := ⟨"fixture.art"⟩ => { explanation := "Actual alternative field." }
            | NOUN "person" => model person : ObjectId := ⟨"fixture.person"⟩ => { explanation := "Actual owner." }
          | NOUN "work" => model work : ObjectId := ⟨"fixture.work"⟩ => { explanation := "Actual support target." }
      | VERB "support" => model duty : NKind := .duty => { explanation := "Actual normative effect." }
      | NOUN .obj
        | NOUN "encourage" => model encourage : ObjectId := ⟨"fixture.encourage"⟩ => { explanation := "Actual measure." }

private def printed : List (Lean.Name × Nat × String × String) := [
  (`modifierFrame,922,"1","actoraccording tobasisact"),
  (`derivedRelation,910,"1","甲实施事项关系"),
  (`missingSlots,911,"1","甲事项"),
  (`nominalFrames,912,"1","限定甲限定乙中心，法律规定"),
  (`payloads,913,"1","甲乙丙"),
  (`copularFrame,914,"1","办理为条件"),
  (`referenceFrame,914,"2","人员办理事项"),
  (`groupedFrames,915,"1","主体为基础、统分合"),
  (`nestedNominals,916,"1","领域人员的培训和考核制度"),
  (`nominalCondition,917,"1","退休人员保障"),
  (`predicateCondition,918,"1","同工实行"),
  (`argumentViews,920,"1","主体办理甲类事项和乙类事项"),
  (`malformedViews,920,"2","主体办理限定事项"),
  (`scopedPredicate,923,"1","actoreachcarefullyactwhatcan"),
  (`modalScope,923,"2","actormustact"),
  (`auxiliaryModal,924,"1","actormustwillactobject"),
  (`ambiguousModal,924,"2","actormustoughtactobject"),
  (`automaticDuty,925,"1","actormustperformtask"),
  (`nonModalAux,925,"2","actorwillperformtask"),
  (`mentionedRight,926,"1","persondiscussesrestright"),
  (`assertedRight,927,"1","personhasrestright"),
  (`assertedMembers,928,"1","personhasmaintainorderandunityofduty"),
  (`nestedMeaning,929,"1","everymemberinterest"),
  (`duplicateMeaning,929,"2","everyeachmemberinterest"),
  (`projectedProperty,930,"1","ownerproperty"),
  (`basisDuty,931,"1","personhasaccording tolawpayduty"),
  (`rightsAndDuties,932,"1","personhasstudyofrightandduty"),
  (`aspectsOpen,933,"1","firstandsecondetcaspect"),
  (`aspectsClosed,933,"2","firstandsecondonlyaspect"),
  (`nestedAspects,934,"1","politicsandculturelifeetcaspect"),
  (`conditionalBenefit,935,"1","holderfullyqualifycriterionstatushasfromoneandtworegularlyreceiveaidright"),
  (`qualifiedWork,936,"1","engagedfieldpersontopeopleusefulcreativework"),
  (`nestedWork,937,"1","stateforengagedfieldpersontopeopleusefulworksupportencourageandassist"),
  (`quantifiedGroup,938,"1","anyfirstorsecondact"),
  (`fieldWork,939,"1","stateforengagedscienceorartpersonworksupportencourage"),
  (`sharedRoles,995,"1","agencyandboardeachbycouncilcreatedanditanswer"),
  (`qualifiedSharedOwner,996,"1","publicagencyreformandtrainingplan"),
  (`repeatedQualification,996,"2","publicpublicagency")
]

private def select (a : Article Edition Label Bindings) (name : Lean.Name) :
    Option (Σ db : Registry Edition, Selected db (a.key name)) := do
  let db ← archive [a] articlePreparedWindows.referenceFor? articleOrdinals.editions
    (fun k _ => do
      let (_,n,p,t) ← printed.find? (fun (label,_,_,_) => a.key label == k)
      return (ArticleId.ordinary n,p,t))
  let s ← (db.atEdition (a.key name) .enacted2020).toOption
  return ⟨db,s⟩

private def states : List FactStatus := [.established,.negated,.undetermined]
private def changeRole {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (pos : Nat) (role : UD.DepRel) : Option (Registry Edition) :=
  edit s fun i row => if i == pos then {row with grammar := {row.grammar with dependency := some role}} else row


private def nestedConditions : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select nestedPredicateConditionsFixture `nestedWork
  let root ← (query s `nestedWork).toOption
  let person ← field s `nestedWork.person
  let work ← field s `nestedWork.work
  let engages ← field s `nestedWork.engages
  let useful ← field s `nestedWork.useful
  let fieldObject ← field s `nestedWork.field
  let people ← field s `nestedWork.people
  let (plan,inputs) ← root.conditionInputs.toOption
  let [_,acl,amod] := inputs | none
  let [first] ← acl.owner.relativePredications.toOption | none
  let [second] ← amod.owner.relativePredications.toOption | none
  let [obl] := second.obliques | none
  let (_,body) ← obl.adposition .obl
  let personNominal ← acl.owner.parent?
  let workNominal ← amod.owner.parent?
  let who : ObjectId := ⟨"fixture.caseActor"⟩
  let d ← root.locatedConditionDemands 1 who |>.toOption
  let [(_,holder),(nameAcl,aclKey),(nameAmod,amodKey)] := d.demands | none
  let .qualifiedCondition p1 pred1 obj1 _ := aclKey.role | none
  let .nominalPredicateCondition p2 governor role clause _ := amodKey.role | none
  let [oblique] := clause.obliques | none
  let [beneficiary] := oblique.members | none
  let support ← (root.cursor.children.getD []).find? (fun c => c.node.row.grammar.category == .lex .VERB)
  let matrix ← support.owningPredicateContent.toOption
  let [forTarget] := matrix.obliques | none
  let (_,nominal) ← forTarget.adposition .obl
  let [member] ← nominal.nominalGroupReferenceQualifications.toOption | none
  return (plan.inputs == [`nestedWork.actor,`nestedWork.engages,`nestedWork.useful] &&
    acl.binding.id == engages.id && amod.binding.id == useful.id &&
    acl.owner.node.row.grammar.dependency == some .acl && amod.owner.node.row.grammar.dependency == some .amod &&
    (← personNominal.nominalHead.toOption).id == person.id &&
    (← workNominal.nominalHead.toOption).id == work.id &&
    first.predicate.id == engages.id && first.object.any (·.id == fieldObject.id) &&
    second.predicate.id == useful.id && second.object.isNone && body.id == people.id &&
    nameAcl == acl.name && nameAmod == amod.name && p1 == who && p2 == who &&
    aclKey.occurrence == acl.owner.id && pred1.occurrence == engages.id && obj1.occurrence == fieldObject.id &&
    amodKey.occurrence == amod.owner.id && governor.occurrence == work.id && role == .amod &&
    clause.predicate.occurrence == useful.id && clause.object.isNone && beneficiary.occurrence == people.id &&
    member.qualifiers.relative.length == 2 &&
    member.qualifiers.relative.any (fun q => q.governor.occurrence == person.id && q.frame.predicate.id == engages.id &&
      q.attachment.node.row.grammar.dependency == some .acl) &&
    member.qualifiers.relative.any (fun q => q.governor.occurrence == work.id && q.frame.predicate.id == useful.id &&
      q.attachment.node.row.grammar.dependency == some .amod) &&
    states.all fun x => states.all fun y =>
      d.evaluate .established [(holder,.established),(aclKey,x),(amodKey,y)] == x.and y)).getD false
#guard nestedConditions

private def quantifiedChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select quantifiedGroupFixture `quantifiedGroup
  let act ← field s `quantifiedGroup.act
  let scope ← field s `quantifiedGroup.scope
  let first ← field s `quantifiedGroup.first
  let second ← field s `quantifiedGroup.second
  let frame ← act.predicateContentFor none |>.toOption
  let subject ← frame.subject
  let (marker,g) ← subject.universalGroupWithMarker
  let members ← subject.nominalSelections.toOption
  guard (marker.id == scope.id && g.members.map (·.id) == [first.id,second.id] &&
    members.map (·.head.id) == [first.id,second.id] &&
    marker.binding.any (fun b => b.declaration == some `quantifiedGroup.scope &&
      b.identity.isNone && b.meaning == some (.quantifier .universal)))
  let bad ← edit s fun i row => if i == scope.id then
    {row with value := row.value.map fun values => values.map fun b =>
      {b with identity := some ⟨"fixture.notScope"⟩, meaning := none}} else row
  let changed ← (bad.atEdition (quantifiedGroupFixture.key `quantifiedGroup) .enacted2020).toOption
  let badSubject ← Cursor.at? changed subject.id
  return badSubject.universalGroupWithMarker.isNone &&
    (badSubject.nominalSelections.toOption).isNone).getD false
#guard quantifiedChecks

private def memberConditionChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select nestedMemberConditionsFixture `fieldWork
  let root ← (query s `fieldWork).toOption
  let science ← field s `fieldWork.science
  let art ← field s `fieldWork.art
  let engages ← field s `fieldWork.engages
  let person ← field s `fieldWork.person
  let (plan,inputs) ← root.conditionInputs.toOption
  let parent ← engages.parent?
  let nominal ← parent.parent?
  let [predicate] ← parent.relativePredications.toOption | none
  let target ← predicate.object
  let members ← target.nominalSelections.toOption
  guard ((← nominal.nominalHead.toOption).id == person.id &&
    parent.node.row.grammar.dependency == some .acl && predicate.predicate.id == engages.id &&
    target.node.row.grammar.dependency == some .obj &&
    members.map (·.head.id) == [science.id,art.id])
  let first ← inputs.find? (·.name == `fieldWork.science)
  let second ← inputs.find? (·.name == `fieldWork.art)
  return first.binding.id == science.id && second.binding.id == art.id &&
    target.node.start ≤ first.owner.node.start && first.owner.id ≤ target.id &&
    target.node.start ≤ second.owner.node.start && second.owner.id ≤ target.id &&
    states.all fun x => states.all fun y =>
      plan.evaluate (fun name => if name == first.name then x else if name == second.name then y else .established) == x.or y).getD false
#guard memberConditionChecks

end Local
end SharedAdjunctNativeNested
