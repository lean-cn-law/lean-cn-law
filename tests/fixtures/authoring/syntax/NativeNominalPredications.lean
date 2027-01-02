import tests.fixtures.authoring.support.StaticSourceFixture
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Operations

namespace IndependentClausalScene
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects
edition_family for registered "fixture.nominal-scene" titled "Synthetic nominal context" where
  enacted ("initial",20260101)
  amended ("later",20280101)
formalized_article sample retained_from .enactedinitial where
  | S picture source 27 "9"
    | NOUN .nsubj
      | NOUN .adjunction .nmod as attachment
        | S as ground
          | NOUN "lamps" .nsubj => model actor : ObjectId := ⟨"fixture.lamps"⟩
          | VERB "glow" => model action : ObjectId := ⟨"fixture.glow"⟩
        | ADP "under" .case => model scene : PredicativeNominalContent := .underEventContext
        | PART "of" .case
      | NOUN "bridge" => model figure : ObjectId := ⟨"fixture.bridge"⟩
    | VERB "appears"

private def check : Bool := (show Option Bool from do
  let key := sample.key `picture
  let db ← archive [sample] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k _ => if k == key then some (27,"9","lampsglowunderofbridgeappears") else none)
  for e in articleOrdinals.editions do
    let selected ← (db.atEdition key e).toOption
    let marker ← field selected `picture.scene
    let actor ← field selected `picture.actor
    let action ← field selected `picture.action
    let figure ← field selected `picture.figure
    let ground ← field selected `picture.ground
    let attachment ← field selected `picture.attachment
    let some [_,_,suffix] := attachment.children | none
    let scene ← marker.clausalNominalContext.toOption
    guard (scene.marker.id == marker.id && scene.figure.id == figure.id &&
      scene.attachment.id == attachment.id && scene.ground.clause.id == ground.id &&
      scene.ground.predicate.id == action.id && scene.ground.subject.map Cursor.id == some actor.id &&
      scene.suffix.id == suffix.id && scene.ground.object.isNone && marker.modality.isNone &&
      marker.objectReference.toOption.isNone && suffix.clausalNominalContext.toOption.isNone)
    for (target,role) in [(actor.id,UD.DepRel.obj),(marker.id,.obl),(attachment.id,.obj)] do
      let changed ← selectedEdit selected (fun i row => if i == target then
        {row with grammar.dependency := some role} else row)
      let bad ← (changed.atEdition key e).toOption
      let m ← field bad `picture.scene
      guard m.clausalNominalContext.toOption.isNone
  return true).getD false
#guard check
end IndependentClausalScene

namespace NativeNominalPredications
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "native-nominal-predication" titled "Native nominal predication" where
  enacted ("initial", 20260101)
formalized_article predicationFixture retained_from .enactedinitial where
  | S eligibility source 1 "1"
    | NOUN .nsubj condition head
      | VERB .adjunction .acl
        | ADJ "joint" .advmod => model joint : ObjectId := ⟨"fixture.joint"⟩ => { explanation := "Actual manner." }
        | ADV "lawfully" .advmod => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Actual additional qualification." }
        | VERB "operate" => model operation : ObjectId := ⟨"fixture.operation"⟩ => { explanation := "Actual qualifying action." }
        | PART "which", { explanation := "Relative clause marker." }
      | NOUN "enterprise" => model head : ObjectId := ⟨"fixture.enterprise"⟩ => { explanation := "Actual governed member." }
    | VERB "comply" => model kind : NKind := .duty => { explanation := "Actual obligation." }

private def check : Bool := (show Option Bool from do
  let key := predicationFixture.key `eligibility
  let db ← archive [predicationFixture] editionFamily.reference? [.enactedinitial]
    (fun k _ => if k == key then some (1,"1","jointlawfullyoperatewhichenterprisecomply") else none)
  let s ← (db.atEdition key .enactedinitial).toOption
  let root ← (query s `eligibility).toOption
  let head ← field s `eligibility.head
  let operation ← field s `eligibility.operation
  let joint ← field s `eligibility.joint
  let lawful ← field s `eligibility.lawful
  let kind ← field s `eligibility.kind
  guard (kind.modality == some .duty)
  let plan ← (root.locatedConditionDemands (0 : Nat) (oid "party")).toOption
  let [(input,condition)] := plan.demands | none
  let .qualifiedMembership person category qualifiers := condition.role | none
  guard (input == `eligibility.head && person == oid "party" &&
    category.occurrence == head.id && category.identity == oid "enterprise" &&
    qualifiers.map (·.member.identity) == ([oid "operation",oid "joint",oid "lawful"].map ObjectRef.object) &&
    qualifiers.map (·.member.occurrence) == [operation.id,joint.id,lawful.id] &&
    qualifiers.map (·.relation) == [.acl,.advmod,.advmod] &&
    qualifiers.map (·.governor) == [head.id,operation.id,operation.id])
  let [base,operating,jointness,lawfulness] ← condition.qualifiedMembershipComponents | none
  let statuses := [FactStatus.established,.negated,.undetermined]
  guard (statuses.all fun status => statuses.all fun j => statuses.all fun l =>
    let facts : Observations Nat := [(base,.established),(operating,status),(jointness,j),(lawfulness,l)]
    plan.evaluate .established facts == status.and (j.and l))
  for removeIdentity in [false,true] do
    let changed ← selectedEdit s (fun i row => if i == joint.id then
      if removeIdentity then {row with value := none} else {row with grammar.dependency := some .obj}
      else row)
    let bad ← (changed.atEdition key .enactedinitial).toOption
    let altered ← (query bad `eligibility).toOption
    guard ((altered.locatedConditionDemands (0 : Nat) (oid "party")).toOption.isNone)
  return true).getD false
#guard check
end NativeNominalPredications

namespace NestedNominalPredication
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.LegalModel
edition_family for registered "nested-nominal-predication" titled "Nested nominal predication" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S authority source 1 "1"
    | VERB as frame
      | VERB "decide" => model decideAction : ObjectId := ⟨"fixture.decide"⟩ => { explanation := "Governing action." }
      | NOUN .obj
        | NOUN .adjunction .nmod
          , { description := "Both decisions concern these instruments.", adjunctDistribution := .distributive }
          | NOUN
            | VERB .adjunction .acl
              , { description := "Both instruments are concluded with the counterpart.", adjunctDistribution := .distributive }
              | ADP .adjunction .obl
                | ADP "with", { explanation := "Actual oblique." }
                | NOUN "counterpart" .obl => model counterparty : ObjectId := ⟨"fixture.counterparty"⟩ => { explanation := "Actual counterpart." }
              | VERB "conclude" => model concluded : ObjectId := ⟨"fixture.conclude"⟩ => { explanation := "Relative predicate." }
              | PART "that", { explanation := "Actual relative marker." }
            | NOUN
              | NOUN "treaty" => model treaty : ObjectId := ⟨"fixture.treaty"⟩ => { explanation := "Instrument." }
              | CCONJ "and"
              | NOUN "agreement" .conj => model agreement : ObjectId := ⟨"fixture.agreement"⟩ => { explanation := "Instrument." }
          | PART "of" .case, { explanation := "Nominal relation." }
        | NOUN
          | NOUN "approval" => model approval : ObjectId := ⟨"fixture.approval"⟩ => { explanation := "Actual decision object." }
          | CCONJ "and"
          | NOUN "withdrawal" .conj => model withdrawal : ObjectId := ⟨"fixture.withdrawal"⟩ => { explanation := "Actual decision object." }

private def check : Bool := (show Option Bool from do
  let key := fixture.key `authority
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial]
    (fun k _ => if k == key then some (1,"1","decidewithcounterpartconcludethattreatyandagreementofapprovalandwithdrawal") else none)
  let s ← (db.atEdition key .enactedinitial).toOption
  let action ← field s `authority.decideAction
  let frame ← (action.predicateContentFor none).toOption
  let obj ← frame.object
  let members ← obj.nominalGroupReferenceQualifications.toOption
  guard (frame.subject.isNone &&
    members.map (·.head.identity) == [.object (oid "approval"),.object (oid "withdrawal")] &&
    members.map (·.head.occurrence) == [(← field s `authority.approval).id,(← field s `authority.withdrawal).id])
  let counterpart ← field s `authority.counterparty
  let concluded ← field s `authority.concluded
  for member in members do
    guard (member.qualifiers.nominal.map (·.member.identity) == [.object (oid "treaty"),.object (oid "agreement")] &&
      member.qualifiers.nominal.all (fun edge => edge.relation == .nmod && edge.governor == member.head.occurrence))
    guard (member.qualifiers.relative.map (·.governor.identity) == [.object (oid "treaty"),.object (oid "agreement")])
    for relative in member.qualifiers.relative do
      let [scope] := relative.frame.obliques | none
      let (_,body) ← scope.adposition .obl
      guard (relative.frame.predicate.id == concluded.id && relative.frame.subject.isNone &&
        body.id == counterpart.id && body.objectId.toOption == some (oid "counterparty"))
  let changed ← selectedEdit s (fun _ row => if row.grammar.dependency == some .acl then
    {row with grammar.dependency := some .nmod} else row)
  let bad ← (changed.atEdition key .enactedinitial).toOption
  let v ← field bad `authority.decideAction
  let malformed := (v.predicateContentFor none).toOption.bind (·.object)
  guard (malformed.all (fun c => c.nominalGroupReferenceQualifications.toOption.isNone))
  return true).getD false
#guard check
end NestedNominalPredication

namespace NativeNominalizedAction
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-nominalized-action" titled "Native nominalized action" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S assurance source 1 "1"
    | NOUN "state" .nsubj => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Actual outer actor." }
    | VERB
      | VERB "guarantees", { explanation := "Governing act." }
      | NOUN
        | VERB as usage
          | NOUN .obj
            | NOUN
              | ADJ "natural" .amod => model natural : ObjectId := ⟨"fixture.natural"⟩ => { explanation := "Object quality." }
              | NOUN "resources" => model resource : ObjectId := ⟨"fixture.resource"⟩ => { explanation := "Actual object." }
            | PART "of", { explanation := "Nominalizing case marker." }
          | ADJ "reasonable" .advmod => model reasonable : ObjectId := ⟨"fixture.reasonable"⟩ => { explanation := "Actual manner." }
          | VERB "use" => model action : ObjectId := ⟨"fixture.use"⟩ => { explanation := "Actual embedded action." }
      | NOUN "duty", { explanation := "Independent outer description." }

private def check (e : Edition) : Bool := (show Option Bool from do
  let key := fixture.key `assurance
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k _ => if k == key then some (1,"1","stateguaranteesnaturalresourcesofreasonableuseduty") else none)
  let s ← (db.atEdition key e).toOption
  let usage ← field s `assurance.usage
  let [frame] ← usage.nominalizedPredications.toOption | none
  let obj ← frame.object
  let [(head,edges)] ← obj.nominalGroupQualifications.toOption | none
  let reasonable ← usage.role .advmod
  guard (frame.subject.isNone && frame.predicate.id == (← field s `assurance.action).id &&
    frame.predicate.actionIdentity.toOption == some (oid "use") &&
    head.identity == oid "resource" && head.occurrence == (← field s `assurance.resource).id &&
    reasonable.id == (← field s `assurance.reasonable).id &&
    reasonable.objectId.toOption == some (oid "reasonable") &&
    edges.map (·.member.identity) == [oid "natural"] &&
    edges.map (·.member.occurrence) == [(← field s `assurance.natural).id] &&
    edges.all (fun edge => edge.relation == .amod && edge.governor == head.occurrence))
  let changed ← selectedEdit s (fun i row => if i == reasonable.id then
    {row with grammar.dependency := some .obj} else row)
  let bad ← (changed.atEdition key e).toOption
  let malformed ← field bad `assurance.usage
  guard (malformed.nominalizedPredications.toOption.isNone)
  return true).getD false
#guard articleOrdinals.editions.all check
end NativeNominalizedAction

namespace NativeNestedPredicateProjection
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.LegalModel
edition_family for registered "native-nested-predicate-projection" titled "Nested predicate projection" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S implement source 1 "1"
    | NOUN "agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual actor." }
    | VERB as actions
      | VERB
        | VERB "implements" => model apply : ObjectId := ⟨"fixture.apply"⟩ => { explanation := "Governing action." }
        | VERB .xcomp as content
          | ADP .adjunction .obl
            | ADP "under", { explanation := "Actual basis." }
            | NOUN "law" .obl => model law : ObjectId := ⟨"fixture.law"⟩ => { explanation := "Basis." }
          | VERB
            | VERB "govern" => model govern : ObjectId := ⟨"fixture.govern"⟩ => { explanation := "Embedded predicate." }
            | NOUN "matters" .obj => model matters : ObjectId := ⟨"fixture.matters"⟩ => { explanation := "Embedded object." }
      | PUNCT ","
      | VERB .conj
        | VERB "build" => model build : ObjectId := ⟨"fixture.build"⟩ => { explanation := "Second action." }
        | NOUN "system" .obj => model system : ObjectId := ⟨"fixture.system"⟩ => { explanation := "Second object." }

private def check (e : Edition) : Bool := (show Option Bool from do
  let key := fixture.key `implement
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k _ => if k == key then some (1,"1","agencyimplementsunderlawgovernmatters,buildsystem") else none)
  let s ← (db.atEdition key e).toOption
  let actions ← field s `implement.actions
  let g ← actions.projectedGroup
  let [first,second] := g.members | none
  let action ← field s `implement.apply
  let build ← field s `implement.build
  let agency ← field s `implement.agency
  guard (first.node.start ≤ action.id && action.id ≤ first.id &&
    second.node.start ≤ build.id && build.id ≤ second.id &&
    action.actionIdentity.toOption == some (oid "apply") && build.actionIdentity.toOption == some (oid "build"))
  let a ← (action.predicateContentFor none).toOption
  let b ← (build.predicateContentFor none).toOption
  guard (a.subject.map (·.id) == some agency.id && b.subject.map (·.id) == some agency.id &&
    a.object.isNone && b.object.map (·.id) == some (← field s `implement.system).id)
  let [frame] ← (action.embeddedComplement .xcomp).toOption | none
  let content ← field s `implement.content
  let [under] := frame.obliques | none
  let (_,law) ← under.adposition .obl
  guard (frame.clause.id == content.id && frame.predicate.id == (← field s `implement.govern).id &&
    frame.predicate.actionIdentity.toOption == some (oid "govern") && frame.subject.isNone &&
    frame.object.map (·.id) == some (← field s `implement.matters).id &&
    law.id == (← field s `implement.law).id && law.objectId.toOption == some (oid "law"))
  let changed ← selectedEdit s (fun i row => if i == under.id then
    {row with grammar.dependency := some .obj} else row)
  let bad ← (changed.atEdition key e).toOption
  let v ← field bad `implement.apply
  guard ((v.embeddedComplement .xcomp).toOption.isNone)
  return true).getD false
#guard articleOrdinals.editions.all check
end NativeNestedPredicateProjection

namespace NativeProvisionAction
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "native-provision-action" titled "Source-authorized action" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S authorize source 1 "1"
    | NOUN "agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual actor." }
    | VERB
      | AUX "may" .aux => model modality : NKind := .permission => { explanation := "Permitted, not performed." }
      | ADP .adjunction .obl
        , { description := "Actual statutory scope applies to both coordinated transfer targets.", adjunctDistribution := .distributive }
        | ADP "under" => model legalBasis : NormativeBasis := .sourceRequired => { explanation := "Requires legal authority." }
        | NOUN .obl
          | NOUN "statute" .nmod => model statute : ObjectId := ⟨"fixture.statute"⟩ => { explanation := "Actual instrument." }
          | NOUN "provision" => model provision : ObjectId := ⟨"fixture.provision"⟩ => { explanation := "Actual provision." }
      | VERB "transfer" => model transfer : ObjectId := ⟨"fixture.transfer"⟩ => { explanation := "Actual conduct." }
      | NOUN .obj
        | NOUN "parcel" => model parcel : ObjectId := ⟨"fixture.parcel"⟩ => { explanation := "First target." }
        | CCONJ "and"
        | NOUN "building" .conj => model building : ObjectId := ⟨"fixture.building"⟩ => { explanation := "Second target." }

private def check : Bool := (show Option Bool from do
  let key := fixture.key `authorize
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial]
    (fun k _ => if k == key then some (1,"1","agencymayunderstatuteprovisiontransferparcelandbuilding") else none)
  let s ← (db.atEdition key .enactedinitial).toOption
  let action ← field s `authorize.transfer
  let frame ← action.predication.toOption
  let plan ← (frame.prepareQualifiedProvisionMembers (0 : Nat)).toOption
  let statute ← field s `authorize.statute
  let provision ← field s `authorize.provision
  let scope ← frame.distributed.head?
  let (_,nominal) ← scope.adposition .obl
  let [(head,edges)] ← nominal.nominalGroupQualifications.toOption | none
  guard (head.occurrence == provision.id && head.identity == oid "provision" &&
    edges.map (·.member.occurrence) == [statute.id] &&
    edges.map (·.member.identity) == [oid "statute"] && edges.all (·.relation == .nmod) &&
    plan.kind == .permission)
  let [parcel,building] := plan.members | none
  let .participation p := parcel.participation.role | none
  let .participation b := building.participation.role | none
  guard (p.target.identity == .object (oid "parcel") && b.target.identity == .object (oid "building") &&
    p.target.occurrence == (← field s `authorize.parcel).id &&
    b.target.occurrence == (← field s `authorize.building).id)
  let facts : Observations Nat := [(parcel.basis,.established),(parcel.participation,.established),
    (building.basis,.undetermined),(building.participation,.negated)]
  let reports ← plan.reports .established (oid "agency") facts
  guard (reports.map (fun (member,report) => (member,report.applicability.and report.observed)) ==
    [(oid "parcel",.established),(oid "building",.negated)])
  let changed ← selectedEdit s (fun i row => if i == statute.id then
    {row with grammar.dependency := some .amod} else row)
  let bad ← (changed.atEdition key .enactedinitial).toOption
  let altered ← field bad `authorize.transfer
  guard ((altered.predication.toOption.bind (fun f => (f.prepareQualifiedProvisionMembers (0 : Nat)).toOption)).isNone)
  return true).getD false
#guard check
end NativeProvisionAction

namespace CopularSharedSubject
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.LegalModel
edition_family for registered "copular-shared-subject" titled "Shared subject and qualified nominal predications" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S identity source 1 "1"
    | PROPN "Office" .nsubj => model office : ObjectId := ⟨"fixture.office"⟩ => { explanation := "Actual subject." }
    | PUNCT ","
    | S as frames
      | S
        | AUX "is" .cop, { explanation := "Copula." }
        | NOUN
          | NOUN .nmod
            | NOUN "council" => model council : ObjectId := ⟨"fixture.council"⟩ => { explanation := "Principal." }
            | PART "'s" .case, { explanation := "Genitive marker." }
          | NOUN "executor" => model executive : ObjectId := ⟨"fixture.executor"⟩ => { explanation := "Qualified role." }
      | PUNCT ","
      | S .conj
        | AUX "is" .cop, { explanation := "Copula." }
        | NOUN
          | ADJ "highest" .amod => model rank : ObjectId := ⟨"fixture.rank"⟩ => { explanation := "Independent qualification." }
          | NOUN "agency" => model agency : ObjectRef  := (.category ⟨"fixture.org"⟩ ⟨"fixture.agency"⟩) => { explanation := "Predicated legal category." }
  | S contrast source 2 "1"
    | PROPN "Office" .nsubj => model office : ObjectId := ⟨"fixture.office"⟩ => { explanation := "Overt outer subject." }
    | S as frames
      | S
        | AUX "is" .cop, { explanation := "Copula." }
        | NOUN "executor" => model executive : ObjectId := ⟨"fixture.executor"⟩ => { explanation := "First role." }
      | CCONJ "and"
      | S .conj
        | PROPN "Board" .nsubj => model board : ObjectId := ⟨"fixture.board"⟩ => { explanation := "Independent local subject." }
        | AUX "is" .cop, { explanation := "Copula." }
        | NOUN "authority" => model authority : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Separate role." }

private def check (e : Edition) : Bool := (show Option Bool from do
  let key := fixture.key `identity
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k _ => if k == key then some (1,"1","Office,iscouncil'sexecutor,ishighestagency")
      else if k == fixture.key `contrast then some (2,"1","OfficeisexecutorandBoardisauthority") else none)
  let s ← (db.atEdition key e).toOption
  let root ← field s `identity
  let [execution,administration] ← root.copularPredications.toOption | none
  let office ← field s `identity.office
  let council ← field s `identity.council
  let rank ← field s `identity.rank
  guard (execution.subject.map (·.id) == some office.id && administration.subject.map (·.id) == some office.id &&
    execution.head.id == (← field s `identity.executive).id &&
    execution.head.objectId.toOption == some (oid "executor") &&
    administration.head.id == (← field s `identity.agency).id &&
    administration.head.objectReference.toOption == some (.category ⟨"fixture.org"⟩ ⟨"fixture.agency"⟩) &&
    execution.copula.modality.isNone && administration.copula.modality.isNone)
  let [ex] ← execution.nominal.nominalGroupReferenceQualifications.toOption | none
  let [ad] ← administration.nominal.nominalGroupReferenceQualifications.toOption | none
  guard (ex.qualifiers.nominal.map (·.member.occurrence) == [council.id] &&
    ex.qualifiers.nominal.all (fun edge => edge.relation == .nmod && edge.governor == execution.head.id) &&
    ad.qualifiers.nominal.map (·.member.occurrence) == [rank.id] &&
    ad.qualifiers.nominal.all (fun edge => edge.relation == .amod && edge.governor == administration.head.id))
  let other ← (db.atEdition (fixture.key `contrast) e).toOption
  let contrast ← field other `contrast
  let [left,right] ← contrast.copularPredications.toOption | none
  guard (left.subject.map (·.id) == some (← field other `contrast.office).id &&
    right.subject.map (·.id) == some (← field other `contrast.board).id)
  let crossed ← selectedEdit s (fun i row => if i == administration.clause.id then
    {row with grammar.dependency := some .ccomp} else row)
  let bad ← (crossed.atEdition key e).toOption
  let wrong ← field bad `identity
  guard (wrong.copularPredications.toOption.isNone)
  let detached ← Cursor.at? bad administration.clause.id
  let [alone] ← detached.copularPredications.toOption | none
  guard (alone.subject.isNone)
  let withoutSubject ← selectedEdit s (fun i row => if i == office.id then
    {row with grammar.dependency := some .obj} else row)
  let badSubject ← (withoutSubject.atEdition key e).toOption
  let without ← field badSubject `identity
  guard (without.copularPredications.toOption.all (fun frames => frames.all (·.subject.isNone)))
  let wrongModifier ← selectedEdit s (fun _ row => if row.grammar.dependency == some .nmod then
    {row with grammar.dependency := some .obj} else row)
  let badModifier ← (wrongModifier.atEdition key e).toOption
  let wrongRoot ← field badModifier `identity
  let [wrongExecution,_] ← wrongRoot.copularPredications.toOption | none
  guard (wrongExecution.head.objectId.toOption == some (oid "executor") &&
    wrongExecution.nominal.nominalGroupReferenceQualifications.toOption.isNone)
  return true).getD false
#guard articleOrdinals.editions.all check
end CopularSharedSubject

namespace PronominalArguments
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.LegalModel
edition_family for registered "pronominal-arguments" titled "Actual pronominal argument roles" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S antecedent source 1 "1"
    | NOUN "committee" => model body : ObjectRef :=
        (.category ⟨"fixture.organ"⟩ ⟨"fixture.committee"⟩) => { explanation := "Interpreted legal category." }
    | VERB "acts", { explanation := "Independent source." }
  | S roles source 2 "1"
    | PRON "they" .nsubj => model actor := antecedent.body =>
        { explanation := "Explicitly identified antecedent; not guessed from the word." }
    | VERB "notify" => model action : ObjectId := ⟨"fixture.notify"⟩ => { explanation := "Governing act." }
    | PRON "them" .obj => model target : ObjectId := ⟨"fixture.recipient"⟩ => { explanation := "Separate recipient." }
    | ADP .adjunction .obl
      | ADP "through", { explanation := "Introduces intermediary." }
      | PRON "them" .obl => model intermediary : ObjectRef :=
          (.category ⟨"fixture.organ"⟩ ⟨"fixture.intermediary"⟩) => { explanation := "Distinct occurrence, same spelling." }
  | S nominal source 3 "1"
    | NOUN as qualified
      | PRON .adjunction .nmod
        | PRON "their" => model owner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Explicit owner." }
      | NOUN "Office" => model head : ObjectId := ⟨"fixture.office"⟩ => { explanation := "Qualified object." }
    | VERB "acts", { explanation := "Governing act." }

private def check (e : Edition) : Bool := (show Option Bool from do
  let key := fixture.key `roles
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k _ => if k == fixture.key `antecedent then some (1,"1","committeeacts")
      else if k == key then some (2,"1","theynotifythemthroughthem")
      else if k == fixture.key `nominal then some (3,"1","theirOfficeacts") else none)
  let s ← (db.atEdition key e).toOption
  let action ← field s `roles.action
  let frame ← (action.predicateContentFor none).toOption
  let actor ← frame.subject
  let target ← frame.object
  let [scope] := frame.obliques | none
  let (_,intermediary) ← scope.adposition .obl
  guard (actor.id == (← field s `roles.actor).id &&
    actor.objectReference.toOption == some (.category ⟨"fixture.organ"⟩ ⟨"fixture.committee"⟩) &&
    action.actionIdentity.toOption == some (oid "notify") &&
    target.id == (← field s `roles.target).id && target.objectId.toOption == some (oid "recipient") &&
    intermediary.id == (← field s `roles.intermediary).id &&
    intermediary.objectReference.toOption == some (.category ⟨"fixture.organ"⟩ ⟨"fixture.intermediary"⟩) &&
    target.id != intermediary.id)
  let n ← (db.atEdition (fixture.key `nominal) e).toOption
  let qualified ← field n `nominal.qualified
  let [(head,edges)] ← qualified.nominalGroupQualifications.toOption | none
  let owner ← field n `nominal.owner
  guard (head.identity == oid "office" && head.occurrence == (← field n `nominal.head).id &&
    edges.map (·.member.identity) == [oid "owner"] && edges.map (·.member.occurrence) == [owner.id] &&
    edges.all (fun edge => edge.relation == .nmod && edge.governor == head.occurrence))
  for removeIdentity in [true,false] do
    let changed ← selectedEdit s (fun i row => if i == target.id then
      if removeIdentity then {row with value := none}
      else {row with grammar.dependency := some .obl} else row)
    let bad ← (changed.atEdition key e).toOption
    let v ← field bad `roles.action
    let selected := (v.predicateContentFor none).toOption.bind (·.object)
    guard (selected.all (fun obj => obj.objectId.toOption != some (oid "recipient")))
  return true).getD false
#guard articleOrdinals.editions.all check
end PronominalArguments

namespace TypedCopulaFixture
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.LegalModel
edition_family for registered "typed-copula" titled "Typed copula" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S status source 1 "1"
    | NOUN "council" .nsubj => model actor : ObjectRef := (.category ⟨"fixture.classes"⟩ ⟨"fixture.council"⟩) => { explanation := "Actual subject." }
    | AUX "is" .cop => model classification : NKind := .definition => { explanation := "The actual legal effect." }
    | NOUN
      | ADJ "highest" .amod => model rank : ObjectId := ⟨"fixture.rank"⟩ => { explanation := "Actual qualification." }
      | NOUN "body" => model body : ObjectId := ⟨"fixture.body"⟩ => { explanation := "Actual predicate." }
  | S neutral source 2 "1"
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.otherActor"⟩ => { explanation := "Actual subject." }
    | AUX "is" .cop, { explanation := "Grammar alone is not modality." }
    | NOUN "body" => model body : ObjectId := ⟨"fixture.otherBody"⟩ => { explanation := "Actual predicate." }

private def check (e : Edition) : Bool := (show Option Bool from do
  let key := fixture.key `status
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k _ => if k == key then some (1,"1","councilishighestbody")
      else if k == fixture.key `neutral then some (2,"1","actorisbody") else none)
  let s ← (db.atEdition key e).toOption
  let root ← field s `status
  let [frame] ← root.copularPredications.toOption | none
  let actor ← frame.subject
  guard (actor.id == (← field s `status.actor).id &&
    actor.objectReference.toOption == some (.category ⟨"fixture.classes"⟩ ⟨"fixture.council"⟩) &&
    frame.head.id == (← field s `status.body).id && frame.head.objectId.toOption == some (oid "body") &&
    frame.copula.id == (← field s `status.classification).id &&
    frame.copula.id == (← atPath s [1]).id && frame.copula.node.row.grammar.dependency == some .cop &&
    frame.copula.modality == some .definition)
  let other ← (db.atEdition (fixture.key `neutral) e).toOption
  let neutral ← field other `neutral
  let [untyped] ← neutral.copularPredications.toOption | none
  guard (untyped.copula.modality.isNone && untyped.head.objectId.toOption == some (oid "otherBody"))
  let changed ← selectedEdit s (fun i row => if i == frame.copula.id then
    {row with grammar.dependency := some .obj} else row)
  let bad ← (changed.atEdition key e).toOption
  let altered ← field bad `status
  guard (altered.copularPredications.toOption.all (fun frames => frames.all (fun f => f.copula.modality.isNone)))
  return true).getD false
#guard articleOrdinals.editions.all check
end TypedCopulaFixture

namespace NativeWholeClausalArguments
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-whole-clause" titled "Whole clausal argument" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S duties source 1 "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.whole.authority"⟩ => { explanation := "Shared governing subject." }
    | VERB as frames
      | VERB
        | VERB "organize" => model organize : ObjectId := ⟨"fixture.whole.organize"⟩ => { explanation := "First independent action." }
        | VERB .xcomp model hiring : ObjectId := ⟨"fixture.whole.hiring"⟩
          | VERB "hire" => model hire : ObjectId := ⟨"fixture.whole.hire"⟩ => { explanation := "Actual inner predicate." }
          | NOUN "staff" .obj => model staff : ObjectId := ⟨"fixture.whole.staff"⟩ => { explanation := "Actual inner object." }
      | CCONJ "and"
      | VERB .conj
        | VERB "encourage" => model encourage : ObjectId := ⟨"fixture.whole.encourage"⟩ => { explanation := "Second independent action." }
        | VERB .xcomp model training : ObjectId := ⟨"fixture.whole.training"⟩
          | VERB "train" => model train : ObjectId := ⟨"fixture.whole.train"⟩ => { explanation := "Actual inner predicate." }
          | NOUN "staff" .obj => model trainees := duties.staff => { explanation := "Same object identity, distinct occurrence." }
  | S reporting source 1 "2"
    | NOUN "authority" .nsubj => model authority := duties.authority => { explanation := "Actual actor." }
    | VERB "reports" => model reports : ObjectId := ⟨"fixture.whole.report"⟩ => { explanation := "Governing predicate." }
    | S .ccomp model contents : ObjectId := ⟨"fixture.whole.contents"⟩
      | NOUN "staff" .nsubj => model staff := duties.staff => { explanation := "Inner subject." }
      | VERB "train" => model train := duties.train => { explanation := "Inner predicate." }
  | S precondition source 1 "3"
    | S .csubj model conduct : ObjectId := ⟨"fixture.whole.conduct"⟩
      | VERB "train" => model train := duties.train => { explanation := "Actual subject clause's inner head." }
    | AUX "is" .cop, { explanation := "Only grammar." }
    | NOUN "required" => model requirement : ObjectId := ⟨"fixture.whole.requirement"⟩ => { explanation := "Actual nominal predicate." }
  | S unresolved source 1 "4"
    | NOUN "authority" .nsubj => model authority := duties.authority => { explanation := "Actual actor." }
    | VERB
      | VERB "organize" => model organize := duties.organize => { explanation := "Independent action." }
      | VERB .xcomp
        | VERB "hire" => model hire := duties.hire => { explanation := "Only an inner predicate, no whole-clause identity." }
        | NOUN "staff" .obj => model staff := duties.staff => { explanation := "Inner object is not the clause." }

private def check (e : Edition) : Bool := (show Option Bool from do
  let key := fixture.key `duties
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k _ => if k == key then some (1,"1","authorityorganizehirestaffandencouragetrainstaff")
      else if k == fixture.key `reporting then some (1,"2","authorityreportsstafftrain")
      else if k == fixture.key `precondition then some (1,"3","trainisrequired")
      else if k == fixture.key `unresolved then some (1,"4","authorityorganizehirestaff") else none)
  let s ← (db.atEdition key e).toOption
  let organize ← field s `duties.organize
  let encourage ← field s `duties.encourage
  let hiring ← field s `duties.hiring
  let training ← field s `duties.training
  let hire ← field s `duties.hire
  let train ← field s `duties.train
  let staff ← field s `duties.staff
  let trainees ← field s `duties.trainees
  let whole1 ← (organize.wholeClausalArgument .xcomp).toOption
  let whole2 ← (encourage.wholeClausalArgument .xcomp).toOption
  let [inner1] ← (organize.embeddedComplement .xcomp).toOption | none
  let [inner2] ← (encourage.embeddedComplement .xcomp).toOption | none
  guard (whole1.occurrence == hiring.id && whole2.occurrence == training.id &&
    whole1.identity == oid "whole.hiring" && whole2.identity == oid "whole.training" &&
    whole1.occurrence != whole2.occurrence && inner1.clause.id == hiring.id && inner2.clause.id == training.id &&
    inner1.predicate.id == hire.id && inner2.predicate.id == train.id &&
    inner1.object.map (·.id) == some staff.id && inner2.object.map (·.id) == some trainees.id &&
    staff.objectId.toOption == trainees.objectId.toOption && staff.id != trainees.id &&
    whole1.occurrence != staff.id && whole2.occurrence != trainees.id)
  let report ← (db.atEdition (fixture.key `reporting) e).toOption
  let reportVerb ← field report `reporting.reports
  let contents ← field report `reporting.contents
  let reporting ← (reportVerb.wholeClausalArgument .ccomp).toOption
  guard (reporting.occurrence == contents.id && reporting.identity == oid "whole.contents")
  let subjectScope ← (db.atEdition (fixture.key `precondition) e).toOption
  let pre ← field subjectScope `precondition
  let [copula] ← pre.copularPredications.toOption | none
  let conduct ← copula.subject
  guard (conduct.id == (← field subjectScope `precondition.conduct).id &&
    conduct.objectId.toOption == some (oid "whole.conduct") &&
    conduct.node.row.grammar.dependency == some .csubj &&
    conduct.id != (← field subjectScope `precondition.train).id)
  let missing ← (db.atEdition (fixture.key `unresolved) e).toOption
  let v ← field missing `unresolved.organize
  guard ((v.wholeClausalArgument .xcomp).toOption.isNone)
  let a ← (organize.predicateContentFor none).toOption
  let b ← (encourage.predicateContentFor none).toOption
  let [first] ← (a.participationDemands (0 : Nat)).toOption | none
  let [second] ← (b.participationDemands (0 : Nat)).toOption | none
  let .participation p := first.role | none
  let .participation q := second.role | none
  guard (p.target == whole1.asReference && q.target == whole2.asReference && p.clausalRole == some .xcomp &&
    q.clausalRole == some .xcomp && p.predicate.identity == some (oid "whole.organize") &&
    q.predicate.identity == some (oid "whole.encourage") &&
    p.subject.occurrence == (← field s `duties.authority).id && p.subject == q.subject)
  let statuses := [FactStatus.established,.negated,.undetermined]
  guard (statuses.all fun f => statuses.all fun g =>
    let facts : Observations Nat := [(first,f),(second,g)]
    (first.qualifiedParticipationReport .established (oid "whole.authority") facts).any (fun r =>
      r.applicability.and r.observed == f) &&
    (second.qualifiedParticipationReport .established (oid "whole.authority") facts).any (fun r =>
      r.applicability.and r.observed == g))
  let facts : Observations Nat := [(first,.established),(second,.established)]
  guard ([first,second].all fun k =>
    (k.qualifiedParticipationReport .established (oid "whole.wrong") facts).any
      (fun r => r.applicability.and r.observed == .negated))
  let changed ← selectedEdit s (fun i row => if i == training.id then
    {row with grammar.dependency := some .advcl} else row)
  let bad ← (changed.atEdition key e).toOption
  let badVerb ← field bad `duties.encourage
  guard ((badVerb.wholeClausalArgument .xcomp).toOption.isNone &&
    ((badVerb.predicateContentFor none).toOption.bind (fun f => (f.participationDemands (0 : Nat)).toOption)).isNone)
  return true).getD false
#guard articleOrdinals.editions.all check
end NativeWholeClausalArguments

namespace NativeModifierParticle
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.LegalModel
edition_family for registered "native-modifier-particle" titled "Marked particle and actual lexical modifier" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S marked source 1 "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.marker.authority"⟩ => { explanation := "Actual actor." }
    | VERB "requires" => model requires : ObjectId := ⟨"fixture.marker.requires"⟩ => { explanation := "Main predicate." }
    | NOUN "filing" .obj => model filing : ObjectId := ⟨"fixture.marker.filing"⟩ => { explanation := "Actual object." }
    | VERB .adjunction .advcl
      | PART "to" .mark, { explanation := "Only infinitival marking." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.marker.act"⟩ => { explanation := "The actual lexical modifier." }
  | S compound source 1 "2"
    | NOUN "authority" .nsubj => model authority := marked.authority => { explanation := "Actual actor." }
    | VERB "requires" => model requires := marked.requires => { explanation := "Main predicate." }
    | NOUN "filing" .obj => model filing := marked.filing => { explanation := "Actual object." }
    | VERB .adjunction .advcl
      | PART "to" .mark, { explanation := "Only infinitival marking." }
      | VERB "act" => model act := marked.act => { explanation := "First real lexical operand." }
      | CCONJ "and"
      | VERB "report" .conj => model report : ObjectId := ⟨"fixture.marker.report"⟩ => { explanation := "Second real lexical operand, not a marker." }

private def check (e : Edition) : Bool := (show Option Bool from do
  let key := fixture.key `marked
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k _ => if k == key then some (1,"1","authorityrequiresfilingtoact")
      else if k == fixture.key `compound then some (1,"2","authorityrequiresfilingtoactandreport") else none)
  let s ← (db.atEdition key e).toOption
  let root ← field s `marked
  let scope ← root.role .advcl
  let [single] ← scope.markedVerbalModifier.toOption | none
  guard (single.predicate.id == (← field s `marked.act).id &&
    single.predicate.actionIdentity.toOption == some (oid "marker.act") &&
    some single.predicate.id == ((← scope.children)[1]?).map (·.id) && single.subject.isNone)
  let other ← (db.atEdition (fixture.key `compound) e).toOption
  let host ← field other `compound
  let multi ← host.role .advcl
  let [first,second] ← multi.markedVerbalModifier.toOption | none
  guard (first.predicate.id == (← field other `compound.act).id &&
    second.predicate.id == (← field other `compound.report).id &&
    first.predicate.id != second.predicate.id)
  let marker ← scope.role .mark
  let changed ← selectedEdit s (fun i row => if i == marker.id then
    {row with grammar.dependency := some .obj} else row)
  let bad ← (changed.atEdition key e).toOption
  let altered ← field bad `marked
  let a ← altered.role .advcl
  guard (a.markedVerbalModifier.toOption.isNone)
  return true).getD false
#guard articleOrdinals.editions.all check
end NativeModifierParticle

namespace NativeCopularLayout
open CnLaw.Syntax
private structure Part where
  id : Nat
  cat : PhraseStructure.Cat
  dep : Option UD.DepRel := none
  adjunct : Bool := false
  terminal : Bool := true
private def subject : Part := ⟨0,.lex .NOUN,some .nsubj,false,true⟩
private def marker : Part := ⟨1,.lex .AUX,some .cop,false,true⟩
private def nominal : Part := ⟨2,.lex .NOUN,none,false,true⟩
private def punctuation : Part := ⟨3,.lex .PUNCT,none,false,true⟩
private def read (parts : List Part) : Except CopularLayoutFailure (CopularLayout Part) :=
  CopularLayout.fromChildren (fun p => some p.cat) (·.dep) (·.adjunct) (·.terminal)
    (fun a b => a.id == b.id) parts
private def check (parts : List Part) : Nat :=
  match read parts with
  | .ok layout => if layout.copula.id == 1 && layout.complement.id == 2 then
      if layout.subject.any (·.id == 0) then 1 else if layout.subject.isNone then 2 else 99
    else 99
  | .error .conflict => 3
  | .error .missingField => 4
  | .error .wrongSource => 5
#guard check [subject,marker,nominal,punctuation] == 1
#guard check [marker,nominal] == 2
#guard check [subject,{subject with id := 4},marker,nominal] == 3
#guard check [subject,nominal] == 4
#guard check [subject,marker,{marker with id := 5},nominal] == 4
#guard check [subject,{marker with terminal := false},nominal] == 5
#guard check [subject,{marker with cat := .lex .VERB},nominal] == 5
#guard check [subject,marker,{nominal with cat := .S}] == 5
#guard check [subject,marker,{nominal with cat := .lex .ADJ}] == 5
#guard check [subject,marker,nominal,{nominal with id := 4}] == 5
#guard check [subject,marker,nominal,⟨4,.lex .ADV,some .advmod,false,true⟩] == 5
private def extended (parts : List Part) : Except CopularLayoutFailure (CopularLayout Part) :=
  CopularLayout.fromChildren (fun p => some p.cat) (·.dep) (·.adjunct) (·.terminal)
    (fun a b => a.id == b.id) parts true

private def clause : Part := ⟨2,.S,none,false,false⟩
private def adjective : Part := ⟨2,.lex .ADJ,none,false,true⟩
private def verb : Part := ⟨2,.lex .VERB,none,false,false⟩
private def degree : Part := ⟨4,.lex .ADV,some .advmod,false,true⟩
private def oblique : Part := ⟨5,.lex .ADP,some .obl,true,false⟩
private def particle : Part := ⟨6,.lex .PART,some .discourse,false,true⟩
#guard (extended [subject,degree,marker,clause]).toOption.any fun l =>
  l.kind == .clausal && l.complement.id == 2 && l.modifiers.map (·.id) == [4]
#guard (extended [subject,marker,oblique,adjective,particle]).toOption.any fun l =>
  l.kind == .adjectival && l.modifiers.map (·.id) == [5,6]
#guard (extended [subject,marker,oblique,verb]).toOption.any fun l =>
  l.kind == .verbal && l.modifiers.map (·.id) == [5]
#guard (extended [marker,nominal]).toOption.any fun l =>
  l.subject.isNone && l.kind == .nominal
#guard (extended [subject,marker,degree,nominal]).toOption.any fun l =>
  l.kind == .nominal && l.modifiers.map (·.id) == [4]
#guard (extended [oblique,subject,marker,clause]).toOption.any fun l =>
  l.kind == .clausal && l.modifiers.map (·.id) == [5] && l.subject.any (·.id == 0)
#guard (extended [{oblique with cat := .lex .NOUN, adjunct := false, terminal := true},
    subject,marker,clause]).toOption.any fun l =>
  l.kind == .clausal && l.modifiers.map (·.id) == [5]
#guard (extended [subject,marker,clause,oblique]).toOption.isNone
#guard (extended [subject,marker,oblique,clause]).toOption.isNone
#guard (extended [subject,marker,adjective,{adjective with id := 7}]).toOption.isNone
#guard (extended [subject,marker,{adjective with dep := some .amod}]).toOption.isNone
#guard (extended [subject,marker,{clause with terminal := true}]).toOption.isNone
#guard (extended [subject,marker,particle,adjective]).toOption.isNone
#guard (extended [subject,marker,adjective,{particle with dep := none}]).toOption.isNone
#guard (extended [subject,marker,adjective,{degree with dep := some .obj}]).toOption.isNone
end NativeCopularLayout

namespace IndependentUnspecifiedDomain
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.Organization
edition_family for registered "fixture.unknown-domain" titled "Synthetic restrictions" where
  enacted ("first",20260101)
  amended ("second",20280101)

formalized_article sample retained_from .enactedfirst where
  | S statement source 27 "9"
    | NOUN "birds" .nsubj => model subject : ObjectId := ⟨"fixture.birds"⟩
    | VERB
      | ADP .adjunction .obl
        | ADP "within"
        | NOUN "an area" .obl => model domain : SourceOperation := .unspecifiedDomain
      | VERB "nest" => model act : ObjectId := ⟨"fixture.nest"⟩

private def check : Bool := (show Option Bool from do
  let k := sample.key `statement
  let db ← archive [sample] editionFamily.reference? [.enactedfirst,.amendedsecond]
    (fun key _ => if key == k then some (27,"9","birdswithinan areanest") else none)
  for e in articleOrdinals.editions do
    let selected ← (db.atEdition k e).toOption
    let action ← field selected `statement.act
    let domain ← field selected `statement.domain
    let subject ← field selected `statement.subject
    let p ← (action.predicateContentFor none).toOption
    let key ← (p.unspecifiedDomainDemand (oid "observed-area") (19 : Nat)).toOption
    let .withinScope scope verb member (some source) := key.role | none
    guard (key.site == selected.record.site && key.occurrence == domain.id &&
      scope == oid "observed-area" && verb == oid "nest" && member == oid "birds" &&
      source.predicate == action.id && source.subject == subject.id && source.domain == domain.id &&
      domain.objectReference.toOption.isNone && key.read [] == .undetermined &&
      key.read [(key,.established),(key,.negated)] == .undetermined &&
      key.read [(key,.negated)] == .negated && key.read [(key,.established)] == .established &&
      (p.unspecifiedDomainDemand ⟨""⟩ (19 : Nat)).toOption.isNone)
    let other ← (p.unspecifiedDomainDemand (oid "different-area") (19 : Nat)).toOption
    guard (key.read [(other,.established)] == .undetermined)
    let changed ← selectedEdit selected (fun i row => if i == domain.id then
      {row with value := none} else row)
    let bad ← (changed.atEdition k e).toOption
    let verb ← field bad `statement.act
    let frame ← (verb.predicateContentFor none).toOption
    guard (frame.unspecifiedDomainDemand (oid "observed-area") (19 : Nat)).toOption.isNone
  return true).getD false
#guard check
end IndependentUnspecifiedDomain

namespace WholeNominalReferentCondition
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static AuthoringFixtureSupport CnLaw.Objects CnLaw.Organization
edition_family for registered "fixture.whole-nominal-reference" titled "Whole nominal condition" where
  enacted ("initial",20260101)

formalized_article sample retained_from .enactedinitial where
  | S authorization source 1 "1"
    | NOUN "district" .nsubj => model areaClass : ObjectRef :=
        (.category ⟨"fixture.region.system"⟩ ⟨"fixture.region.category"⟩) => { syntaxRef := some `area }
    | NOUN .obl .all
      | NOUN model wholeNeed : ObjectId := ⟨"fixture.full.need"⟩
        | NOUN .adjunction .nmod as localOwner
          | NOUN "local" => model locality : ReferentConstraint := (.sameFromSource `area)
          | PART "of" .case
        | ADJ "actual" .amod => model actual : ObjectId := ⟨"fixture.actual"⟩
        | NOUN "need"
      | CCONJ "and"
      | NOUN "agreement" .conj => model agreement : ObjectId := ⟨"fixture.agreement"⟩
    | VERB "permits" => model mode : NKind := .permission
    | NOUN "later" .obj => model other : ObjectRef :=
        (.category ⟨"fixture.region.system"⟩ ⟨"fixture.region.other"⟩) => { syntaxRef := some `lateArea }

private def check : Bool := (show Option Bool from do
  let provision := sample.key `authorization
  let db ← archive [sample] editionFamily.reference? [.enactedinitial]
    (fun k _ => if k == provision then some (1,"1","districtlocalofactualneedandagreementpermitslater") else none)
  let s ← (db.atEdition provision .enactedinitial).toOption
  let root ← (query s `authorization).toOption
  let whole ← field s `authorization.wholeNeed
  let locality ← field s `authorization.locality
  let localOwner ← field s `authorization.localOwner
  let actual ← field s `authorization.actual
  let head ← whole.nominalHead.toOption
  let area ← (s.syntaxEndpoint `area).toOption
  let late ← (s.syntaxEndpoint `lateArea).toOption
  let who := oid "case.actor"
  let plan ← (root.locatedConditionDemands (0 : Nat) who).toOption
  let [(first,need),(second,agreement)] := plan.demands | none
  let .qualifiedMembership actor category qualifiers := need.role | none
  let [localEdge] := qualifiers.filter (·.attachment == localOwner.id) | none
  let [qualifier] := qualifiers.filter (·.attachment == actual.id) | none
  let areaType ← area.objectReference.toOption
  let .category _ categoryKey := areaType | none
  guard (actor == who && first == `authorization.wholeNeed && second == `authorization.agreement &&
    category.identity == oid "full.need" && category.occurrence == whole.id && head.id != whole.id &&
    head.objectReference.toOption.isNone && need.occurrence == whole.id && qualifiers.length == 2 &&
    localEdge.governor == whole.id && localEdge.relation == .nmod && localEdge.member.occurrence == locality.id &&
    localEdge.member.identity == areaType && localEdge.referring == some (locality.id,.sameFromSource `area) &&
    qualifier.governor == whole.id && qualifier.member.identity == .object (oid "actual") &&
    qualifier.referring.isNone && area.id < locality.id && locality.id < late.id)
  let [base,localFact,actualFact] ← need.qualifiedMembershipComponents | none
  guard (localFact.occurrence == localOwner.id && actualFact.occurrence == actual.id)
  let wrong := {localEdge with member := {localEdge.member with identity := .object categoryKey}}
  let wrongFact : FactKey Nat := {localFact with role := .qualifiedMembership who category [wrong]}
  let yes : Observations Nat := [(base,.established),(localFact,.established),
    (actualFact,.established),(agreement,.established)]
  let occurrence : DatedOccurrenceKey Nat := ⟨oid "case.event",0⟩
  let context : SourceCaseContext Nat := {
    site := s.record.site
    assessment := occurrence
    person := who
    matter := oid "case.matter"
    events := [⟨whole.id,occurrence⟩,⟨agreement.occurrence,occurrence⟩]
    participants := [⟨area.id,oid "actual.placeA"⟩,⟨locality.id,oid "actual.placeA"⟩] }
  let located ← root.conditionPlan.toOption
  let program ← (located.prepareScopedOrdinary root.cursor context []).toOption
  let facts : Observations (ScopedObservationInstance Nat) :=
    program.reads.flatMap (fun row => row.2.observations.map fun key => (key,.established))
  guard ((context.checkRoster program.eventSources program.participantSources).isOk &&
    (context.sameSourceReferent s locality.id `area).toOption == some .established)
  let correct ← (located.prepareScopedOrdinary root.cursor context facts).toOption
  let different := {context with participants :=
    [⟨area.id,oid "actual.placeA"⟩,⟨locality.id,oid "actual.placeB"⟩]}
  let wrongPlace ← (located.prepareScopedOrdinary root.cursor different facts).toOption
  let missing := {context with participants := [⟨area.id,oid "actual.placeA"⟩]}
  let missingPlace ← (located.prepareScopedOrdinary root.cursor missing facts).toOption
  let otherPerson ← (located.prepareScopedOrdinary root.cursor
    {context with person := oid "case.other"} facts).toOption
  let wrongTime := facts.map fun (key,status) =>
    ({key with instanceId := {key.instanceId with event := {key.instanceId.event with instant := 1}}},status)
  let stale ← (located.prepareScopedOrdinary root.cursor context wrongTime).toOption
  let forgedSite := {context with site := {context.site with identity := ⟨"fixture.wrongSite"⟩}}
  let malformed := {context with events := [⟨whole.id,occurrence⟩,
    ⟨agreement.occurrence,{occurrence with instant := 1}⟩]}
  guard (program.evaluate .established == .undetermined &&
    correct.evaluate .established == .established &&
    wrongPlace.evaluate .established == .negated &&
    missingPlace.evaluate .established == .undetermined &&
    otherPerson.evaluate .established == .undetermined &&
    stale.evaluate .established == .undetermined &&
    (located.prepareScopedOrdinary root.cursor forgedSite facts).toOption.isNone &&
    (located.prepareScopedOrdinary root.cursor malformed facts).toOption.isNone)
  guard (plan.evaluate .established yes == .established &&
    plan.evaluate .established [(base,.established),(wrongFact,.established),
      (actualFact,.established),(agreement,.established)] == .undetermined &&
    plan.evaluate .established [(base,.established),({localFact with instanceId := 1},.established),
      (actualFact,.established),(agreement,.established)] == .undetermined)
  for name in [`missingArea,`lateArea] do
    let changed ← selectedEdit s (fun i row => if i == locality.id then
      {row with value := row.value.map (fun bindings => bindings.map (fun value =>
        {value with meaning := some (.referentConstraint (.sameFromSource name))}))} else row)
    let bad ← (changed.atEdition provision .enactedinitial).toOption
    let node ← (query bad `authorization).toOption
    guard ((node.locatedConditionDemands (0 : Nat) who).toOption.isNone)
  let conflicting ← selectedEdit s (fun i row => if i == locality.id then
    {row with value := row.value.map (fun bindings => bindings.map (fun value =>
      {value with identity := some (oid "fabricated")}))} else row)
  let bad ← (conflicting.atEdition provision .enactedinitial).toOption
  let node ← (query bad `authorization).toOption
  return (node.locatedConditionDemands (0 : Nat) who).toOption.isNone).getD false

#guard check
end WholeNominalReferentCondition
