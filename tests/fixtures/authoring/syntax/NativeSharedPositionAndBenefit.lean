import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Audit

namespace SharedAdjunctNativePositions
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
edition_family for registered "native-shared-position-controls" titled "Synthetic role and enumeration controls" where
  enacted ("2020-01-01", 20200101)

formalized_article legalBasisFixture retained_from .enacted2020 where
  | S basisDuty source 931 "1" model obligation
    | NOUN .nsubj condition person
      | NOUN "person" => model person : ObjectId := ⟨"fixture.basisPerson"⟩ => { explanation := "Holder." }
    | VERB
      | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
      | NOUN .obj
        | VERB .adjunction .acl
          | ADP .adjunction .advmod
            | ADP "according to" => model basis : NormativeBasis := .sourceRequired => { explanation := "Legal source requirement." }
            | NOUN "law" .obl => model law : ObjectId := ⟨"fixture.basisLaw"⟩ => { explanation := "Actual source." }
          | VERB "pay" => model act : ObjectId := ⟨"fixture.basisAction"⟩ => { explanation := "Action." }
        | NOUN "duty" => model kind : NKind := .duty => { explanation := "Actual modality." }

formalized_article sharedModalContentFixture retained_from .enacted2020 where
  | S rightsAndDuties source 932 "1" model position
    | NOUN .nsubj condition holder
      | NOUN "person" => model holder : ObjectId := ⟨"fixture.sharedHolder"⟩ => { explanation := "Holder." }
    | VERB
      | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Normative assertion." }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB "study" => model act : ObjectId := ⟨"fixture.sharedContent"⟩ => { explanation := "Shared action." }
          | PART "of", { explanation := "Relativizer." }
          , { description := "Applies separately to both modalities.", adjunctDistribution := .distributive }
        | NOUN
          | NOUN
            | NOUN "right" => model right : NKind := .right => { explanation := "Actual right." }
          | CCONJ "and", { explanation := "Coordination." }
          | NOUN "duty" .conj => model duty : NKind := .duty => { explanation := "Actual duty." }

formalized_article sourceBenefitFixture retained_from .enacted2020 where
  | S conditionalBenefit source 935 "1" model entitlement
    | NOUN .nsubj condition actor
      | NOUN "holder" => model actor : ObjectId := ⟨"fixture.benefitHolder"⟩ => { explanation := "Actual holder." }
    | VERB .adjunction .advmod condition trigger
      | ADV "fully" .advmod => model degree : ObjectId := ⟨"fixture.benefitDegree"⟩ => { explanation := "Degree qualification, not an independent condition." }
      | VERB "qualify" => model trigger : ObjectId := ⟨"fixture.benefitTrigger"⟩ => { explanation := "Actual circumstance." }
      | NOUN .obj
        | NOUN "criterion" .nmod => model criterion : ObjectId := ⟨"fixture.triggerCriterion"⟩ => { explanation := "Qualification." }
        | NOUN "status" => model target : ObjectId := ⟨"fixture.triggerStatus"⟩ => { explanation := "Actual condition object." }
    | VERB
      | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
      | NOUN .obj
        | VERB .adjunction .acl
          | ADP .adjunction .advmod
            | ADP "from" => model sourceRole : ArgumentStructure.ThetaRole := .source => { explanation := "Actual providers." }
            | NOUN .obl
              | NOUN "one" => model one : ObjectId := ⟨"fixture.firstProvider"⟩ => { explanation := "First source." }
              | CCONJ "and", { explanation := "Coordination." }
              | NOUN "two" .conj => model two : ObjectId := ⟨"fixture.secondProvider"⟩ => { explanation := "Second source." }
          | ADV "regularly" .advmod => model frequency : ObjectId := ⟨"fixture.frequency"⟩ => { explanation := "Not a source." }
          | VERB "receive" => model act : ObjectId := ⟨"fixture.benefitReceipt"⟩ => { explanation := "Actual action." }
          | NOUN "aid" .obj => model aid : ObjectId := ⟨"fixture.benefitAid"⟩ => { explanation := "Actual object." }
        | NOUN "right" => model kind : NKind := .right => { explanation := "Actual right." }

formalized_article duplicateLegalBasisFixture retained_from .enacted2020 where
  | S duplicateBasis source 931 "2" model obligation
    | NOUN .nsubj condition person
      | NOUN "person" => model person : ObjectId := ⟨"fixture.basisPerson"⟩ => { explanation := "Holder." }
    | VERB
      | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
      | NOUN .obj
        | VERB .adjunction .acl
          | ADP .adjunction .advmod
            | ADP "according to" => model basis : NormativeBasis := .sourceRequired => { explanation := "Legal source requirement." }
            | NOUN "law" .obl => model law : ObjectId := ⟨"fixture.basisLaw"⟩ => { explanation := "Actual source." }
          | ADP .adjunction .advmod
            | ADP "according to" => model secondBasis : NormativeBasis := .sourceRequired => { explanation := "Second actual source requirement." }
            | NOUN "law" .obl => model secondLaw : ObjectId := ⟨"fixture.basisLaw"⟩ => { explanation := "Same law, different occurrence." }
          | VERB "pay" => model act : ObjectId := ⟨"fixture.basisAction"⟩ => { explanation := "Action." }
        | NOUN "duty" => model kind : NKind := .duty => { explanation := "Actual modality." }

formalized_article movedSharedContentFixture retained_from .enacted2020 where
  | S movedContent source 932 "2" model position
    | NOUN .nsubj condition holder
      | NOUN "person" => model holder : ObjectId := ⟨"fixture.sharedHolder"⟩ => { explanation := "Holder." }
    | VERB
      | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Normative assertion." }
      | NOUN .obj
        | NOUN
          | NOUN
            | VERB .adjunction .acl
              | VERB "study" => model act : ObjectId := ⟨"fixture.sharedContent"⟩ => { explanation := "Shared action." }
              | PART "of", { explanation := "Relativizer." }
              , { description := "Applies separately to both modalities.", adjunctDistribution := .distributive }
            | NOUN "right" => model right : NKind := .right => { explanation := "Actual right." }
          | CCONJ "and", { explanation := "Coordination." }
          | NOUN "duty" .conj => model duty : NKind := .duty => { explanation := "Actual duty." }

private def printed : List (Lean.Name × Nat × String × String) := [
  (`duplicateBasis,931,"2","personhasaccording tolawaccording tolawpayduty"),
  (`movedContent,932,"2","personhasstudyofrightandduty"),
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


private def basisChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select legalBasisFixture `basisDuty
  let root ← (query s `basisDuty).toOption
  let act ← field s `basisDuty.act
  let person ← field s `basisDuty.person
  let law ← field s `basisDuty.law
  let legalSource : LawSource.Provision := ⟨.registered "fixture-basis","2020",1,"1"⟩
  let matter : ObjectId := ⟨"fixture.payment"⟩
  let holder ← person.objectId.toOption
  let action ← root.cursor.ascribedAction act |>.toOption
  let eligibility ← action.eligibilityDemands root 1 holder |>.toOption
  let d ← action.statutoryConduct 1 holder legalSource matter |>.toOption
  let lawId ← law.objectId.toOption
  let operation ← act.objectId.toOption
  let eligFacts := eligibility.demands.map (fun (_,k) => (k,FactStatus.established))
  guard (action.position.kind == .duty && d.authority.occurrence == law.id &&
    d.applicability.occurrence == law.id && d.performance.occurrence == act.id &&
    d.authority.role == .statutoryBasis lawId legalSource matter &&
    d.applicability.role == .applicability lawId (some (.pinned legalSource)) operation holder matter &&
    d.performance.role == .statutoryPerformance lawId legalSource holder operation matter &&
    states.all fun authority =>
      let facts := eligFacts ++ [(d.authority,authority),(d.applicability,.established),(d.performance,.established)]
      let duty := eligibility.evaluate .established facts
      duty == .established && d.authority.read facts == authority &&
        d.performance.read facts == .established &&
        duty.and ((d.authority.read facts).and ((d.applicability.read facts).and (d.performance.read facts))) == authority)
  let [scope] := action.modifiers | none
  for (id,role) in [(scope.id,UD.DepRel.amod),(law.id,.nmod)] do
    let bad ← changeRole s id role
    let changed ← (bad.atEdition (legalBasisFixture.key `basisDuty) .enacted2020).toOption
    let r ← Cursor.at? changed root.id
    let a ← Cursor.at? changed act.id
    let b ← r.ascribedAction a |>.toOption
    guard ((b.statutoryConduct 1 holder legalSource matter).toOption.isNone)
  let ⟨_,r⟩ ← select duplicateLegalBasisFixture `duplicateBasis
  let root ← field r `duplicateBasis
  let a ← field r `duplicateBasis.act
  let b ← root.ascribedAction a |>.toOption
  return (b.statutoryConduct 1 holder legalSource matter).toOption.isNone).getD false
#guard basisChecks

private def sharedChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select sharedModalContentFixture `rightsAndDuties
  let root ← (query s `rightsAndDuties).toOption
  let act ← field s `rightsAndDuties.act
  let right ← field s `rightsAndDuties.right
  let duty ← field s `rightsAndDuties.duty
  let holder ← field s `rightsAndDuties.holder
  let actor ← holder.objectId.toOption
  let [r,d] ← root.cursor.ascriptions | none
  guard ((← r.nominal.nominalHead.toOption).id == right.id && (← d.nominal.nominalHead.toOption).id == duty.id && r.kind == .right && d.kind == .duty)
  let actionR ← root.cursor.ascribedActionFor act r.nominal |>.toOption
  let actionD ← root.cursor.ascribedActionFor act d.nominal |>.toOption
  let er ← actionR.eligibilityDemands root 1 actor |>.toOption
  let ed ← actionD.eligibilityDemands root 1 actor |>.toOption
  let access ← actionR.positionConductDemand 1 actor |>.toOption
  let compliance ← actionD.positionConductDemand 1 actor |>.toOption
  guard (actionR.predicate.id == act.id && actionD.predicate.id == act.id &&
    access.role != compliance.role &&
    states.all fun x => states.all fun y =>
      let facts := er.demands.map (fun (_,k) => (k,FactStatus.established)) ++ [(access,x),(compliance,y)]
      er.evaluate .established facts == .established && ed.evaluate .established facts == .established &&
      access.read facts == x && compliance.read facts == y)
  let [modifier] := r.modifiers | none
  let wrong ← edit s fun i row => if i == modifier.id then {row with grammar := {row.grammar with distribution := .unresolved}} else row
  let changed ← (wrong.atEdition (sharedModalContentFixture.key `rightsAndDuties) .enacted2020).toOption
  let changedRoot ← Cursor.at? changed root.id
  guard changedRoot.ascriptions.isNone
  let ⟨_,m⟩ ← select movedSharedContentFixture `movedContent
  let mroot ← field m `movedContent
  return mroot.ascriptions.isNone).getD false
#guard sharedChecks

private def benefitChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← select sourceBenefitFixture `conditionalBenefit
  let root ← (query s `conditionalBenefit).toOption
  let act ← field s `conditionalBenefit.act
  let holder ← field s `conditionalBenefit.actor
  let actor ← holder.objectId.toOption
  let trigger ← field s `conditionalBenefit.trigger
  let degree ← field s `conditionalBenefit.degree
  let criterion ← field s `conditionalBenefit.criterion
  let target ← field s `conditionalBenefit.target
  let source ← field s `conditionalBenefit.sourceRole
  let aid ← field s `conditionalBenefit.aid
  let one ← field s `conditionalBenefit.one
  let two ← field s `conditionalBenefit.two
  let frequency ← field s `conditionalBenefit.frequency
  let a ← root.cursor.ascribedAction act |>.toOption
  let e ← a.eligibilityDemands root 1 actor |>.toOption
  let [(holderName,h),(triggerName,t)] := e.demands | none
  let .qualifiedCondition actual pred obj qs := t.role | none
  guard (holderName == `conditionalBenefit.actor && triggerName == `conditionalBenefit.trigger &&
    actual == actor && pred.occurrence == trigger.id && obj.occurrence == target.id &&
    qs.any (fun q => q.governor == target.id && q.member.occurrence == criterion.id) &&
    qs.any (fun q => q.governor == trigger.id && q.member.occurrence == degree.id) &&
    !e.plan.inputs.contains `conditionalBenefit.degree)
  let [first,second] ← a.memberConduct 1 actor (some .source) |>.toOption | none
  let .ascribedConduct nominal kind observed predicate (some object) qs (some fp) := first.role | none
  let .ascribedConduct nominal2 kind2 observed2 predicate2 (some object2) qs2 (some sp) := second.role | none
  return (kind == .right && kind2 == kind && nominal == a.position.nominal.id && nominal2 == nominal &&
    observed == actor && observed2 == actor && predicate.occurrence == act.id && predicate == predicate2 &&
    object.occurrence == aid.id && object == object2 && fp.marker.marker == source.id && sp.marker == fp.marker &&
    fp.member.occurrence == one.id && sp.member.occurrence == two.id &&
    qs.any (fun q => q.member.occurrence == frequency.id) && qs == qs2 &&
    states.all fun x => states.all fun y =>
      let facts := [(h,x),(t,y),(first,.established),(second,.negated)]
      e.evaluate .established facts == x.and y &&
      first.read facts == .established && second.read facts == .negated)).getD false
#guard benefitChecks

end Local
end SharedAdjunctNativePositions
