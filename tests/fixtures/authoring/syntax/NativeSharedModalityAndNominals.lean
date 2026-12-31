import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Audit

namespace SharedAdjunctNativeModality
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
edition_family for registered "native-shared-modality-controls" titled "Synthetic role and enumeration controls" where
  enacted ("2020-01-01", 20200101)

formalized_article structuralConditionArticle retained_from .enacted2020 where
  | S nominalCondition source 917 "1"
    | S model obligation := CnLaw.NKind.duty
      | NOUN as qualified condition
        | VERB "退休" .acl => model status : ObjectId := ⟨"fixture.retired"⟩ =>
            { explanation := "修饰人员的实际身份" }
        | NOUN "人员" => model person : ObjectId := ⟨"fixture.person"⟩ =>
            { explanation := "被限定对象" }
      | VERB "保障"
  | S predicateCondition source 918 "1"
    | S model obligation := CnLaw.NKind.duty
      | VERB .adjunction .advmod as comparison condition
        | ADJ "同" => model compare : ObjectId := ⟨"fixture.compare"⟩ =>
            { explanation := "述谓关系" }
        | NOUN "工" .obj => model work : ObjectId := ⟨"fixture.work"⟩ =>
            { explanation := "实际比较对象" }
      | VERB "实行"

formalized_article nominalArgumentViews retained_from .enacted2020 where
  | S argumentViews source 920 "1" model frame
    | NOUN "主体" .nsubj => model actor : ObjectId := ⟨"fixture.viewsActor"⟩ =>
        { explanation := "实际主体" }
    | VERB "办理" => model action : ObjectId := ⟨"fixture.viewsAction"⟩ =>
        { explanation := "实际谓词" }
    | NOUN .obj
      | NOUN
        | ADJ "甲类" .amod => model firstQualifier : ObjectId := ⟨"fixture.viewsFirstQualifier"⟩ =>
            { explanation := "限定第一项" }
        | NOUN "事项" => model firstItem : ObjectId := ⟨"fixture.viewsFirstItem"⟩ =>
            { explanation := "第一项" }
      | CCONJ "和"
      | NOUN .conj
        | ADJ "乙类" .amod => model secondQualifier : ObjectId := ⟨"fixture.viewsSecondQualifier"⟩ =>
            { explanation := "限定第二项" }
        | NOUN "事项" => model secondItem : ObjectId := ⟨"fixture.viewsSecondItem"⟩ =>
            { explanation := "第二项" }
  | S malformedViews source 920 "2" model frame
    | NOUN "主体" .nsubj => model actor : ObjectId := ⟨"fixture.badActor"⟩ =>
        { explanation := "实际主体" }
    | VERB "办理" => model action : ObjectId := ⟨"fixture.badAction"⟩ =>
        { explanation := "实际谓词" }
    | NOUN .obj
      | ADJ "限定" .amod => model qualifier : ObjectId := ⟨"fixture.badQualifier"⟩ =>
          { explanation := "实际限定" }
      | NOUN "事项" => model target : ObjectId := ⟨"fixture.badTarget"⟩ =>
          { explanation := "实际对象" }

formalized_article auxiliaryModalityFixture retained_from .enacted2020 where
  | S auxiliaryModal source 924 "1" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.auxActor"⟩ => { explanation := "Subject." }
    | VERB
      | AUX "must" .aux => model duty : NKind := .duty => { explanation := "Actual normative auxiliary." }
      | AUX "will" .aux, { explanation := "A grammatical auxiliary." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.auxAct"⟩ => { explanation := "Event." }
      | NOUN "object" .obj => model target : ObjectId := ⟨"fixture.auxObject"⟩ => { explanation := "Object." }
  | S ambiguousModal source 924 "2" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.duplicateAuxActor"⟩ => { explanation := "Subject." }
    | VERB
      | AUX "must" .aux => model duty : NKind := .duty => { explanation := "First modality." }
      | AUX "ought" .aux => model duplicate : NKind := .duty => { explanation := "Second modality, not an alias." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.duplicateAuxAct"⟩ => { explanation := "Event." }
      | NOUN "object" .obj => model target : ObjectId := ⟨"fixture.duplicateAuxObject"⟩ => { explanation := "Object." }

formalized_article derivedModalRuleFixture retained_from .enacted2020 where
  | S automaticDuty source 925 "1" model obligation
    | NOUN .nsubj condition actor
      | NOUN "actor" => model actor : ObjectId := ⟨"fixture.ruleActor"⟩ => { explanation := "Qualified subject." }
    | VERB
      | AUX "must" .aux => model kind : NKind := .duty => { explanation := "Actual modality." }
      | VERB "perform" => model act : ObjectId := ⟨"fixture.ruleAct"⟩ => { explanation := "Action." }
      | NOUN "task" .obj => model target : ObjectId := ⟨"fixture.ruleTarget"⟩ => { explanation := "Object." }

formalized_article nonModalAuxiliaryFixture retained_from .enacted2020 where
  | S nonModalAux source 925 "2" model frame
    | NOUN .nsubj condition actor
      | NOUN "actor" => model actor : ObjectId := ⟨"fixture.nonModalActor"⟩ => { explanation := "Subject." }
    | VERB
      | AUX "will" .aux => model future : ObjectId := ⟨"fixture.future"⟩ => { explanation := "Future quality, not a modality." }
      | VERB "perform" => model act : ObjectId := ⟨"fixture.nonModalAct"⟩ => { explanation := "Action." }
      | NOUN "task" .obj => model target : ObjectId := ⟨"fixture.nonModalTarget"⟩ => { explanation := "Object." }

formalized_article nominalModalityFixture retained_from .enacted2020 where
  | S mentionedRight source 926 "1" model frame
    | NOUN "person" .nsubj => model person : ObjectId := ⟨"fixture.mentionPerson"⟩ => { explanation := "Subject." }
    | VERB
      | VERB "discusses", { explanation := "Grammatical carrier." }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB "rest" => model rest : ObjectId := ⟨"fixture.mentionRest"⟩ => { explanation := "Content." }
        | NOUN "right" => model kind : NKind := .right => { explanation := "Mentioned right." }

formalized_article assertedNominalModalityFixture retained_from .enacted2020 where
  | S assertedRight source 927 "1" model entitlement
    | NOUN .nsubj condition person
      | NOUN "person" => model person : ObjectId := ⟨"fixture.assertedPerson"⟩ => { explanation := "Subject." }
    | VERB
      | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Affirmatively attributes a normative position." }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB "rest" => model rest : ObjectId := ⟨"fixture.assertedRest"⟩ => { explanation := "Content." }
        | NOUN "right" => model kind : NKind := .right => { explanation := "Actual kind." }

formalized_article assertedAmbiguousModalityFixture retained_from .enacted2020 where
  | S ambiguousRight source 927 "2" model entitlement
    | NOUN .nsubj condition person
      | NOUN "person" => model person : ObjectId := ⟨"fixture.assertedPerson"⟩ => { explanation := "Subject." }
    | VERB
      | AUX "must" .aux => model must : NKind := .duty => { explanation := "First competing direct modality." }
      | AUX "ought" .aux => model ought : NKind := .duty => { explanation := "Second competing direct modality." }
      | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Affirmatively attributes a normative position." }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB "rest" => model rest : ObjectId := ⟨"fixture.assertedRest"⟩ => { explanation := "Content." }
        | NOUN "right" => model kind : NKind := .right => { explanation := "Actual kind." }

formalized_article assertedMembersFixture retained_from .enacted2020 where
  | S assertedMembers source 928 "1" model obligation
    | NOUN .nsubj condition person
      | NOUN "person" => model person : ObjectId := ⟨"fixture.memberPerson"⟩ => { explanation := "Holder." }
    | VERB
      | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB
            | VERB "maintain" => model maintain : ObjectId := ⟨"fixture.maintain"⟩ => { explanation := "Content." }
            | NOUN .obj
              | NOUN "order" => model order : ObjectId := ⟨"fixture.order"⟩ => { explanation := "First object." }
              | CCONJ "and", { explanation := "Coordination." }
              | NOUN "unity" .conj => model unity : ObjectId := ⟨"fixture.unity"⟩ => { explanation := "Second object." }
          | PART "of", { explanation := "Relativizer." }
        | NOUN "duty" => model kind : NKind := .duty => { explanation := "Actual modality." }

formalized_article nominalMeaningFixture retained_from .enacted2020 where
  | S nestedMeaning source 929 "1"
    | NOUN as target
      | NOUN .nmod
        | DET "every" .det => model scope : ScopeQuantifier := .universal => { explanation := "Nested universal." }
        | NOUN "member" => model member : ObjectId := ⟨"fixture.quantifiedMember"⟩ => { explanation := "Nested head." }
      | NOUN "interest" => model interest : ObjectId := ⟨"fixture.quantifiedInterest"⟩ => { explanation := "Outer head." }
  | S duplicateMeaning source 929 "2"
    | NOUN as target
      | NOUN .nmod
        | DET "every" .det => model scope : ScopeQuantifier := .universal => { explanation := "First actual quantifier." }
        | DET "each" .det => model second : ScopeQuantifier := .universal => { explanation := "Second actual quantifier." }
        | NOUN "member" => model member : ObjectId := ⟨"fixture.duplicateMember"⟩ => { explanation := "Nested head." }
      | NOUN "interest" => model interest : ObjectId := ⟨"fixture.duplicateInterest"⟩ => { explanation := "Outer head." }

formalized_article nominalProjectionFixture retained_from .enacted2020 where
  | S projectedProperty source 930 "1"
    | NOUN export_term ownerProperty as property
      | NOUN "owner" .nmod => model owner : ObjectId := ⟨"fixture.projectedOwner"⟩ => { explanation := "Actual owner." }
      | NOUN "property" => model asset : ObjectId := ⟨"fixture.projectedAsset"⟩ => { explanation := "Actual property." }

private def printed : List (Lean.Name × Nat × String × String) := [
  (`ambiguousRight,927,"2","personmustoughthasrestright"),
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

private def useInput {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    {name : Lean.Name} (root : Hit s name) (owner binding : Cursor s) : Bool :=
  (root.conditionInputs.toOption).any fun (plan,inputs) =>
    match inputs with
    | [input] => input.owner.id == owner.id && input.binding.id == binding.id &&
      plan.inputs == [input.name] && states.all fun status =>
        plan.evaluate (fun field => if field == input.name then status else .undetermined) == status
    | _ => false

private def structuralChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select structuralConditionArticle `nominalCondition
  let root ← (query s `nominalCondition).toOption
  let owner ← field s `nominalCondition.qualified
  let person ← field s `nominalCondition.person
  let status ← field s `nominalCondition.status
  let (head,qualifiers) ← owner.nominalStructure.toOption
  guard (head.id == person.id && qualifiers.map (·.id) == [status.id] &&
    useInput root owner owner)
  let who : ObjectId := ⟨"fixture.casePerson"⟩
  let demand ← root.locatedConditionDemands 1 who |>.toOption
  let [(name,key)] := demand.demands | none
  let .qualifiedMembership observed category edges := key.role | none
  guard (name == `nominalCondition.qualified && key.occurrence == owner.id &&
    observed == who && category.occurrence == person.id &&
    edges.any (fun edge => edge.governor == person.id && edge.member.occurrence == status.id && edge.relation == .acl) &&
    states.all fun x => demand.evaluate .established [(key,x)] == x)
  let ⟨_,r⟩ ← select structuralConditionArticle `predicateCondition
  let root ← (query r `predicateCondition).toOption
  let owner ← field r `predicateCondition.comparison
  let compare ← field r `predicateCondition.compare
  let work ← field r `predicateCondition.work
  let [frame] ← owner.conditionalPredications.toOption | none
  guard (frame.predicate.id == compare.id && frame.object.any (·.id == work.id) &&
    useInput root owner owner)
  let demand ← root.locatedConditionDemands 1 who |>.toOption
  let [(name,key)] := demand.demands | none
  let .qualifiedCondition observed predicate object qualifications := key.role | none
  return name == `predicateCondition.comparison && key.occurrence == owner.id &&
    observed == who && predicate.occurrence == compare.id && object.occurrence == work.id &&
    qualifications.isEmpty &&
    states.all fun x => demand.evaluate .established [(key,x)] == x).getD false
#guard structuralChecks

private def argumentChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select nominalArgumentViews `argumentViews
  let action ← field s `argumentViews.action
  let frame ← action.predicateContentFor none |>.toOption
  let obj ← frame.object
  let rows ← obj.nominalGroupQualifications.toOption
  let heads ← obj.nominalSelections.toOption
  let f ← field s `argumentViews.firstItem
  let t ← field s `argumentViews.secondItem
  guard (rows.map (fun row => row.1.occurrence) == [f.id,t.id] &&
    heads.map (·.head.id) == rows.map (fun row => row.1.occurrence))
  let ⟨_,r⟩ ← select nominalArgumentViews `malformedViews
  let action ← field r `malformedViews.action
  let qualifier ← field r `malformedViews.qualifier
  let frame ← action.predicateContentFor none |>.toOption
  let obj ← frame.object
  let target ← field r `malformedViews.target
  let bad ← changeRole r qualifier.id .obj
  let badS ← (bad.atEdition (nominalArgumentViews.key `malformedViews) .enacted2020).toOption
  let badAction ← Cursor.at? badS action.id
  let badFrame ← badAction.predicateContentFor none |>.toOption
  let badObj ← badFrame.object
  return badObj.id == obj.id && (← badObj.nominalHead.toOption).id == target.id &&
    badObj.nominalGroupQualifications.toOption.isNone).getD false
#guard argumentChecks

private def auxiliaryChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select auxiliaryModalityFixture `auxiliaryModal
  let act ← field s `auxiliaryModal.act
  let duty ← field s `auxiliaryModal.duty
  let target ← field s `auxiliaryModal.target
  let p ← act.predicateContentFor none |>.toOption
  let modal ← p.modal
  guard (p.predicate.id == act.id && p.object.any (·.id == target.id) && modal.id == duty.id &&
    modal.modality == some .duty && duty.binding.any (fun b => b.identity.isNone &&
      b.declaration == some `auxiliaryModal.duty && b.meaning == some (.modality .duty)) &&
    duty.node.row.grammar.dependency == some .aux)
  let ⟨_,r⟩ ← select auxiliaryModalityFixture `ambiguousModal
  let a ← field r `ambiguousModal.act
  let .error .conflict := a.predicateContentFor none | none
  let bad ← changeRole s duty.id .advmod
  let changed ← (bad.atEdition (auxiliaryModalityFixture.key `auxiliaryModal) .enacted2020).toOption
  let a ← Cursor.at? changed act.id
  let f ← a.predicateContentFor none |>.toOption
  return f.predicate.id == act.id && f.modal.isNone).getD false
#guard auxiliaryChecks

private def automaticChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select derivedModalRuleFixture `automaticDuty
  let root ← (query s `automaticDuty).toOption
  let actor ← field s `automaticDuty.actor
  let kind ← field s `automaticDuty.kind
  let act ← field s `automaticDuty.act
  let f ← act.predicateContentFor none |>.toOption
  let holder ← f.subject
  guard (f.predicate.id == act.id && f.modal.any (fun m => m.id == kind.id && m.modality == some .duty) &&
    useInput root holder actor)
  let ⟨_,r⟩ ← select nonModalAuxiliaryFixture `nonModalAux
  let a ← field r `nonModalAux.act
  let f ← a.predicateContentFor none |>.toOption
  return f.predicate.id == a.id && f.modal.isNone).getD false
#guard automaticChecks



private def mentionChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select nominalModalityFixture `mentionedRight
  let root ← field s `mentionedRight
  let kind ← field s `mentionedRight.kind
  let rest ← field s `mentionedRight.rest
  let frame ← root.frame
  let p ← frame.predicate.owningPredicateContent.toOption
  let action := p.predicate
  let obj ← p.object
  let (head,modifiers) ← obj.nominalStructure.toOption
  let [relative] := modifiers | none
  let [content] ← relative.relativePredications.toOption | none
  guard (action.identity.isNone && action.binding.isNone && p.modal.isNone &&
    head.id == kind.id && kind.identity.isNone &&
    kind.binding.any (fun b => b.declaration == some `mentionedRight.kind && b.meaning == some (.modality .right)) &&
    relative.node.row.grammar.dependency == some .acl && content.predicate.id == rest.id &&
    root.ascriptions.isNone)
  let bad ← changeRole s relative.id .advcl
  let changed ← (bad.atEdition (nominalModalityFixture.key `mentionedRight) .enacted2020).toOption
  let changedObject ← Cursor.at? changed obj.id
  let changedRelative ← Cursor.at? changed relative.id
  return changedRelative.relativePredications.toOption.isNone &&
    (changedObject.nominalDependents (· == .acl)).toOption.any List.isEmpty).getD false
#guard mentionChecks

private def assertionChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select assertedNominalModalityFixture `assertedRight
  let root ← field s `assertedRight
  let rest ← field s `assertedRight.rest
  let kind ← field s `assertedRight.kind
  let person ← field s `assertedRight.person
  let [position] ← root.ascriptions | none
  let content ← root.ascribedAction rest |>.toOption
  guard (position.kind == .right && position.nominal.id == kind.id &&
    (← position.holder.nominalHead.toOption).id == person.id && content.predicate.id == rest.id)
  let [relative] := position.modifiers | none
  let bad ← changeRole s relative.id .advcl
  let changed ← (bad.atEdition (assertedNominalModalityFixture.key `assertedRight) .enacted2020).toOption
  let badRoot ← Cursor.at? changed root.id
  guard badRoot.ascriptions.isNone
  let bad ← changeRole s position.holder.id .nmod
  let changed ← (bad.atEdition (assertedNominalModalityFixture.key `assertedRight) .enacted2020).toOption
  let badRoot ← Cursor.at? changed root.id
  guard badRoot.ascriptions.isNone
  let ⟨_,ambiguous⟩ ← select assertedAmbiguousModalityFixture `ambiguousRight
  let ambRoot ← field ambiguous `ambiguousRight
  let carrier ← field ambiguous `ambiguousRight.assertion
  let .error .conflict := carrier.predicateContentFor none | none
  return ambRoot.ascriptions.isNone).getD false
#guard assertionChecks

private def memberChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select assertedMembersFixture `assertedMembers
  let root ← (query s `assertedMembers).toOption
  let maintain ← field s `assertedMembers.maintain
  let order ← field s `assertedMembers.order
  let unity ← field s `assertedMembers.unity
  let holder ← field s `assertedMembers.person
  let person ← holder.objectId.toOption
  let action ← root.cursor.ascribedAction maintain |>.toOption
  let eligibility ← action.eligibilityDemands root 1 person |>.toOption
  let facts := eligibility.demands.map (fun (_,key) => (key,FactStatus.established))
  let [(name,key)] := eligibility.demands | none
  guard (name == `assertedMembers.person &&
    key.role == .qualifiedMembership person ⟨holder.id,person⟩ [] &&
    key.occurrence == action.position.holder.id)
  let otherPerson : ObjectId := ⟨"fixture.otherPerson"⟩
  let other ← action.qualifiedHolder 1 otherPerson |>.toOption
  guard (other != key && key.read [(other,.established)] == .undetermined)
  let missingInput ← edit s fun i row => if i == action.position.holder.id then {row with input := none} else row
  let noInput ← (missingInput.atEdition (assertedMembersFixture.key `assertedMembers) .enacted2020).toOption
  let noRoot ← Cursor.at? noInput root.id
  let noAct ← Cursor.at? noInput maintain.id
  let noAction ← noRoot.ascribedAction noAct |>.toOption
  guard ((noAction.qualifiedHolder 1 person).toOption.isNone)
  let missingIdentity ← edit s fun i row => if i == holder.id then {row with value := none} else row
  let noIdentity ← (missingIdentity.atEdition (assertedMembersFixture.key `assertedMembers) .enacted2020).toOption
  let noRoot ← Cursor.at? noIdentity root.id
  let noAct ← Cursor.at? noIdentity maintain.id
  let noAction ← noRoot.ascribedAction noAct |>.toOption
  guard ((noAction.qualifiedHolder 1 person).toOption.isNone)
  let demands ← action.memberConduct 1 person |>.toOption
  let [first,second] := demands | none
  let orderId ← order.objectId.toOption
  let unityId ← unity.objectId.toOption
  let act ← maintain.objectId.toOption
  let reports := [(first,FactStatus.established),(second,.negated)]
  return action.position.kind == .duty && eligibility.evaluate .established facts == .established &&
    first.role == .relation person act orderId && second.role == .relation person act unityId &&
    first.occurrence != second.occurrence && demands.map (·.read reports) == [.established,.negated]).getD false
#guard memberChecks


private def universal (meaning : SourceAtomicMeaning) : Bool :=
  meaning == .quantifier .universal

private def nominalMeaningChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select nominalMeaningFixture `nestedMeaning
  let owner ← field s `nestedMeaning.target
  let interest ← field s `nestedMeaning.interest
  let member ← field s `nestedMeaning.member
  let scope ← field s `nestedMeaning.scope
  let (head,mods) ← owner.nominalStructure.toOption
  let [nested] := mods | none
  let some (q,binding) ← (nested.nominalRoleMeaning .det universal).toOption | none
  guard (head.id == interest.id && (← nested.nominalHead.toOption).id == member.id &&
    (owner.nominalRoleMeaning .det universal).toOption.any Option.isNone && q.id == scope.id &&
    binding.identity.isNone && binding.declaration == some `nestedMeaning.scope)
  let ⟨_,r⟩ ← select nominalMeaningFixture `duplicateMeaning
  let target ← field r `duplicateMeaning.target
  let (_,mods) ← target.nominalStructure.toOption
  let [nested] := mods | none
  let nodes ← (nested.nominalDependents (· == .det)).toOption
  let [(first,f),(second,g)] ← (Cursor.roleMeaningsIn nodes .det universal).toOption | none
  let .error .conflict := nested.nominalRoleMeaning .det universal | none
  return first.id != second.id && f.meaning == g.meaning && f.declaration != g.declaration).getD false
#guard nominalMeaningChecks
private def propertyChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select nominalProjectionFixture `projectedProperty
  let term ← (s.term `projectedProperty.ownerProperty).toOption
  let property ← field s `projectedProperty.property
  let owner ← field s `projectedProperty.owner
  let asset ← field s `projectedProperty.asset
  let ownerId ← owner.objectId.toOption
  let actual ← property.nominalHead.toOption
  guard (term.origin.id == property.id && actual.id == asset.id &&
    property.nominalOwner.toOption == some (some ownerId) &&
    term.origin.nominalOwner.toOption == some (some ownerId))
  let bad ← changeRole s owner.id .obj
  let changed ← (bad.atEdition (nominalProjectionFixture.key `projectedProperty) .enacted2020).toOption
  let badProperty ← Cursor.at? changed property.id
  return badProperty.nominalOwner.toOption != some (some ownerId)).getD false
#guard propertyChecks

end Local
end SharedAdjunctNativeModality
