import tests.fixtures.authoring.support.StaticSourceFixture
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Threshold
import CnLaw.Kernel.Syntax.Tree.PurposeObservation

namespace NativeNominalGroup
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "native-nominal-group" titled "Native nominal group" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article groupFixture retained_from .enactedinitial where
  | S qualified source 1 "1"
    | NOUN as frames
      | NOUN .adjunction .nmod
        | NOUN "owner" => model owner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
        | PART "of" .case, { explanation := "Possessor." }
        , { description := "Owner of both.", adjunctDistribution := .distributive }
      | ADJ .adjunction .amod
        | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Qualification." }
        , { description := "Each is qualified.", adjunctDistribution := .distributive }
      | NOUN
        | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First." }
        | CCONJ "and"
        | NOUN "interests" .conj => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "Second." }

private def check : Bool := (show Option Bool from do
  let key := groupFixture.key `qualified
  let db ← archive [groupFixture] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k _ => if k == key then some (1,"1","owneroflawfulrightsandinterests") else none)
  let s ← (db.atEdition key .enactedinitial).toOption
  let host ← field s `qualified.frames
  let g ← host.projectedGroup
  let owner ← field s `qualified.owner
  let lawful ← field s `qualified.lawful
  guard (identities g.members == some [oid "rights",oid "interests"] &&
    (← atPath s [0,2,0]).id == (← field s `qualified.rights).id &&
    (← atPath s [0,2,2]).id == (← field s `qualified.interests).id &&
    (← atPath s [0,0,0]).id == owner.id && (← atPath s [0,1,0]).id == lawful.id)
  let rows ← host.nominalGroupQualifications.toOption
  guard (rows.map (fun (head,_) => head.identity) == [oid "rights",oid "interests"])
  for (head,edges) in rows do
    guard (edges.map (·.member.occurrence) == [owner.id,lawful.id] &&
      edges.map (·.relation) == [.nmod,.amod] &&
      edges.all (·.governor == head.occurrence))
  let .error .conflict := host.nominalStructure | none
  let bad ← selectedEdit s (fun _ row => if row.grammar.dependency == some .nmod then
      {row with grammar.dependency := some .obj} else row)
  let changed ← (bad.atEdition key .enactedinitial).toOption
  let changedHost ← field changed `qualified.frames
  guard (changedHost.nominalGroupQualifications.toOption.isNone)
  return true).getD false
#guard check
end NativeNominalGroup

namespace NativeNominalVersionGeometry
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "nominal-version-geometry" titled "Nominal version geometry" where
  enacted ("initial", 20260101)
  amended ("second", 20270101)
  amended ("third", 20280101)
formalized_article fixture retained_from .enactedinitial where
  | S versioned source 1 "1"
    -- Protection: actual categories.
    | NOUN "state" .nsubj => model actor : ObjectId := ⟨"fixture.state"⟩ => { explanation := "Actual actor." }
    | VERB "protect" => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Actual action." }
    | NOUN .obj as frames
      | NOUN .adjunction .nmod
        | NOUN
          | NOUN as first
            | ADJ "individual" .amod => model firstKind : ObjectId := ⟨"fixture.individual"⟩ => { explanation := "Independent category." }
            | NOUN "economy" => model firstHead : ObjectId := ⟨"fixture.firstHead"⟩ => { explanation := "Category head." }
          | NOUN .conj retained_from .amendedsecond as second
            | PUNCT ","
            | ADJ "private" .amod => model secondKind : ObjectId := ⟨"fixture.private"⟩ => { explanation := "Independent category." }
            | NOUN "economy" => model secondHead : ObjectId := ⟨"fixture.secondHead"⟩ => { explanation := "Category head." }
          | NOUN .conj retained_from .amendedthird
            | PART "other", { explanation := "Open category." }
            | NOUN as third
              | ADJ "non-public" .amod => model thirdKind : ObjectId := ⟨"fixture.nonpublic"⟩ => { explanation := "Independent category." }
              | NOUN "economy" => model thirdHead : ObjectId := ⟨"fixture.thirdHead"⟩ => { explanation := "Category head." }
        | PART "of" .case, { explanation := "Ownership." }
        , { description := "Classes apply to both.", adjunctDistribution := .distributive }
      | ADJ .adjunction .amod
        | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Actual qualification." }
        , { description := "Each object must be lawful.", adjunctDistribution := .distributive }
      | NOUN
        | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First object." }
        | CCONJ "and"
        | NOUN "interests" .conj => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "Second object." }

private def editions : List Edition := [.enactedinitial,.amendedsecond,.amendedthird]
private def printAt (edition : Edition) : String :=
  "stateprotectindividualeconomy" ++ (if edition == .enactedinitial then "" else ",privateeconomy") ++
  (if edition == .amendedthird then "othernon-publiceconomy" else "") ++ "oflawfulrightsandinterests"
private def categories (edition : Edition) : List ObjectId :=
  [oid "firstHead"] ++ (if edition == .enactedinitial then [] else [oid "secondHead"]) ++
    (if edition == .amendedthird then [oid "thirdHead"] else [])
private def check (e : Edition) : Bool := (show Option Bool from do
  let key := fixture.key `versioned
  let db ← archive [fixture] editionFamily.reference? editions (fun k e =>
    if k == key then some (1,"1",printAt e) else none)
  let s ← (db.atEdition key e).toOption
  let verb ← field s `versioned.protect
  let content ← verb.predication.toOption
  let groups ← content.targets.toOption
  guard (identities (groups.map (·.member)) == some [oid "rights",oid "interests"])
  let observations ← (content.participationDemands (1 : Nat)).toOption
  guard (observations.length == 2)
  for obs in observations do
    let .participation p := obs.role | none
    let direct := p.nominalQualifications.filter (·.governor == p.target.occurrence)
    guard ((direct.filter (·.relation == .nmod)).map (·.member.identity) == (categories e).map ObjectRef.object &&
      (direct.filter (·.relation == .amod)).map (·.member.identity) == [.object (oid "lawful")])
  let bad ← selectedEdit s (fun _ row =>
    if row.grammar.dependency == some .amod && row.grammar.adjunction then
      {row with grammar.dependency := some .obj} else row)
  let changed ← (bad.atEdition key e).toOption
  let changedVerb ← field changed `versioned.protect
  guard ((changedVerb.predication >>= fun p => p.participationDemands (1 : Nat)).toOption.isNone)
  let duplicate ← selectedEdit s (fun _ row =>
    if row.grammar.dependency == some .nsubj then {row with grammar.dependency := some .obj} else row)
  let duplicateSite ← (duplicate.atEdition key e).toOption
  let duplicateVerb ← field duplicateSite `versioned.protect
  guard ((duplicateVerb.predicateContentFor none).toOption.isNone)
  let late ← (db.atEdition key .amendedthird).toOption
  let start (k : ProvisionId) (e : Edition) : Except Failure (Record Label Bindings) :=
    if k == key && e == .enactedinitial then .ok ⟨late.record.site,late.record.tree⟩ else db.record k e
  let cross : Registry Edition := {db with record := start}
  guard ((cross.atEdition key .enactedinitial).toOption.isNone)
  return true).getD false
#guard editions.all check
end NativeNominalVersionGeometry

namespace NativeDirectNominalGroup
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "native-direct-nominal-group" titled "Direct qualified nominal group" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S fixed source 1 "1"
    | NOUN as frames
      | NOUN
        | NOUN .adjunction .compound
          | NOUN "trade" => model trade : ObjectId := ⟨"fixture.trade"⟩ => { explanation := "First field." }
          | NOUN "industry" .conj => model industry : ObjectId := ⟨"fixture.industry"⟩ => { explanation := "Second field." }
        | NOUN "service" => model service : ObjectId := ⟨"fixture.service"⟩ => { explanation := "Head." }
      | CCONJ "and"
      | NOUN .conj
        | ADJ "public" .amod => model publicKind : ObjectId := ⟨"fixture.public"⟩ => { explanation := "Quality." }
        | NOUN "center" => model center : ObjectId := ⟨"fixture.center"⟩ => { explanation := "Head." }

private def check : Bool := (show Option Bool from do
  let key := fixture.key `fixed
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater] (fun k _ =>
    if k == key then some (1,"1","tradeindustryserviceandpubliccenter") else none)
  let s ← (db.atEdition key .enactedinitial).toOption
  let host ← field s `fixed.frames
  let rows ← host.nominalGroupQualifications.toOption
  guard (rows.map (fun (head,_) => head.identity) == [oid "service",oid "center"] &&
    rows.map (fun (_,edges) => edges.map (·.member.identity)) ==
      [[oid "trade",oid "industry"],[oid "public"]])
  let bad ← selectedEdit s (fun _ row => if row.grammar.dependency == some .amod then
    {row with grammar.dependency := some .obj} else row)
  let changed ← (bad.atEdition key .enactedinitial).toOption
  let changedHost ← field changed `fixed.frames
  guard (changedHost.nominalGroupQualifications.toOption.isNone)
  return true).getD false
#guard check
end NativeDirectNominalGroup

namespace NativePredicateMemberObservations
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel AuthoringFixtureSupport
edition_family for registered "native-predicate-members" titled "Predicate member observations" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S exampleFrame source 1 "1"
    | NOUN "agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actor." }
    | VERB as actions
      | VERB
        | VERB "protect" => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "First action." }
        | NOUN .obj
          | VERB .adjunction .acl
            | VERB "serve" => model serve : ObjectId := ⟨"fixture.serve"⟩ => { explanation := "Independent relative goal." }
            | NOUN "people" .obj => model people : ObjectId := ⟨"fixture.people"⟩ => { explanation := "Goal target." }
            , { description := "Shared relative goal.", adjunctDistribution := .distributive }
          | NOUN
            | NOUN
              | ADJ "public" .amod => model publicKind : ObjectId := ⟨"fixture.public"⟩ => { explanation := "Lexical qualification." }
              | NOUN "assets" => model assets : ObjectId := ⟨"fixture.assets"⟩ => { explanation := "First object." }
            | CCONJ "and"
            | NOUN "records" .conj => model records : ObjectId := ⟨"fixture.records"⟩ => { explanation := "Second object." }
      | PUNCT ","
      | VERB .conj
        | VERB "publish" => model publish : ObjectId := ⟨"fixture.publish"⟩ => { explanation := "Second action." }
        | NOUN "notice" .obj => model notice : ObjectId := ⟨"fixture.notice"⟩ => { explanation := "Independent object." }

private def check : Bool := (show Option Bool from do
  let key := fixture.key `exampleFrame
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater] (fun k _ =>
    if k == key then some (1,"1","agencyprotectservepeoplepublicassetsandrecords,publishnotice") else none)
  let s ← (db.atEdition key .enactedinitial).toOption
  let protect ← field s `exampleFrame.protect
  let publish ← field s `exampleFrame.publish
  let frame ← protect.predication.toOption
  let next ← publish.predication.toOption
  let targets ← frame.targets.toOption
  guard (identities (targets.map (·.member)) == some [oid "assets",oid "records"])
  let keys ← (frame.participationDemands (1 : Nat)).toOption
  let following ← (next.participationDemands (1 : Nat)).toOption
  let [assets,records] := keys | none
  let [notice] := following | none
  let .participation a := assets.role | none
  let .participation b := records.role | none
  let .participation c := notice.role | none
  guard (a.target.identity == .object (oid "assets") && b.target.identity == .object (oid "records") &&
    c.target.identity == .object (oid "notice") && c.relative.isEmpty &&
    a.relative == b.relative && a.relative.length == 1 &&
    a.qualifiers.map (·.identity) == [.object (oid "public")] && b.qualifiers.isEmpty)
  let [relative] := a.relative | none
  guard (relative.actual.predicate.identity == some (oid "serve") &&
    relative.actual.subject.isNone && relative.actual.object.map (·.identity) == some (oid "people"))
  let [qualification] ← assets.participationQualificationDemands | none
  let facts := [(assets,.established),(records,.established),(notice,.established),(qualification,.undetermined)]
  let reports ← [assets,records,notice].mapM (fun k => k.qualifiedParticipationReport .established (oid "agency") facts)
  guard (reports.map (fun r => r.applicability.and r.observed) == [.undetermined,.established,.established])
  let outside ← [assets,records,notice].mapM (fun k => k.qualifiedParticipationReport .established (oid "wrong") facts)
  guard (outside.all (·.applicability == .negated))
  let publicNode ← field s `exampleFrame.publicKind
  let bad ← selectedEdit s (fun i row => if i == publicNode.id then {row with grammar.dependency := some .obj} else row)
  let changed ← (bad.atEdition key .enactedinitial).toOption
  let changedVerb ← field changed `exampleFrame.protect
  guard ((changedVerb.predication >>= fun p => p.participationDemands (1 : Nat)).toOption.isNone)
  return true).getD false
#guard check
end NativePredicateMemberObservations

namespace ControlledPredicateGroup
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "controlled-predicate-group" titled "Controlled nonfinite subject" where
  enacted ("initial", 20260101)
formalized_article controlled retained_from .enactedinitial where
  | S measures source 1 "1"
    | NOUN "Agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Overt controller." }
    | ADP .adjunction .advcl
      | ADP "by" => model instrument : ArgumentStructure.ThetaRole := .instrument => { explanation := "Means marker." }
      | VERB .xcomp as actions
        | VERB
          | VERB "collect" => model collect : ObjectId := ⟨"fixture.collect"⟩ => { explanation := "First means." }
          | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.records"⟩ => { explanation := "Actual object." }
        | CCONJ "and"
        | VERB .conj
          | VERB "publish" => model publish : ObjectId := ⟨"fixture.publish"⟩ => { explanation := "Second means." }
          | NOUN "notices" .obj => model notices : ObjectId := ⟨"fixture.notices"⟩ => { explanation := "Actual object." }
        , { description := "Both nonfinite actions have the overt clause controller.", controlledSubject := true }
    | VERB "informs" => model informs : ObjectId := ⟨"fixture.informs"⟩ => { explanation := "Separate matrix verb." }

private def check : Bool := (show Option Bool from do
  let key := controlled.key `measures
  let db ← archive [controlled] editionFamily.reference? [.enactedinitial] (fun k _ =>
    if k == key then some (1,"1","Agencybycollectrecordsandpublishnoticesinforms") else none)
  let s ← (db.atEdition key .enactedinitial).toOption
  let group ← field s `measures.actions
  let g ← group.coordination
  let a ← field s `measures.collect
  let b ← field s `measures.publish
  let frames ← [a,b].mapM (fun v => v.openComplement.toOption)
  guard (g.members.length == 2 && frames.all (fun p =>
    (p.subject.bind (fun c => c.objectId.toOption)) == some (oid "agency") &&
    p.complement.id == group.id))
  let actual ← [a,b].mapM (fun v => v.predication.toOption)
  let keys ← actual.mapM (fun p => (p.participationDemands (1 : Nat)).toOption)
  let [[first],[second]] := keys | none
  let observations := [(first,.established),(second,.undetermined)]
  let good ← [first,second].mapM (fun k => k.qualifiedParticipationReport .established (oid "agency") observations)
  let wrong ← [first,second].mapM (fun k => k.qualifiedParticipationReport .established (oid "other") observations)
  let denied ← [first,second].mapM (fun k => k.qualifiedParticipationReport .negated (oid "agency") observations)
  guard (good.map (fun r => r.applicability.and r.observed) == [.established,.undetermined] &&
    wrong.all (fun r => r.applicability.and r.observed == .negated) &&
    denied.all (fun r => r.applicability.and r.observed == .negated))
  for role in [false,true] do
    let corrupt ← selectedEdit s (fun i row =>
      if i != group.id then row else if role then {row with grammar.dependency := some .obj}
      else {row with grammar.details.controlledSubject := false})
    let changed ← (corrupt.atEdition key .enactedinitial).toOption
    for name in [`measures.collect,`measures.publish] do
      let v ← field changed name
      guard (v.predication.toOption.isNone &&
        v.openComplement.toOption.all (fun frame => frame.subject.isNone))
  return true).getD false
#guard check
end ControlledPredicateGroup

namespace DirectSupportedPredicateGroup
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "direct-supported-group" titled "Shared predicate arguments" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S administer source 1 "1"
    | NOUN "Agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual subject." }
    | VERB as actions
      | ADP .adjunction .obl
        | ADP "over" => model targetRole : ArgumentStructure.ThetaRole := .theme => { explanation := "Target role." }
        | NOUN "entities" .obl => model entities : ObjectId := ⟨"fixture.entities"⟩ => { explanation := "Actual target." }
      | ADP .adjunction .obl
        | ADP "under" => model basisRole : CnLaw.NormativeBasis := .sourceRequired => { explanation := "Legal source required." }
        | NOUN "law" .obl => model law : ObjectId := ⟨"fixture.law"⟩ => { explanation := "Actual legal basis." }
      | VERB "perform" .compound, { explanation := "Grammatical support, not another action." }
      | VERB
        | VERB "inspect" => model inspect : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "First action." }
        | CCONJ "and"
        | VERB "regulate" .conj => model regulate : ObjectId := ⟨"fixture.regulate"⟩ => { explanation := "Second action." }

  | S distinctBranches source 2 "1"
    | NOUN "Agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual subject." }
    | VERB
      | VERB
        | VERB "publish" => model publish : ObjectId := ⟨"fixture.publish"⟩ => { explanation := "Independent act." }
        | NOUN "notices" .obj => model notices : ObjectId := ⟨"fixture.notices"⟩ => { explanation := "Only first branch." }
      | VERB .conj as actions
        | CCONJ "and" .cc, { explanation := "Actual conjunct marker." }
        | ADP .adjunction .obl
          | ADP "over" => model targetRole : ArgumentStructure.ThetaRole := .theme => { explanation := "Target role." }
          | NOUN "entities" .obl => model entities : ObjectId := ⟨"fixture.entities"⟩ => { explanation := "Actual target." }
        | VERB "perform" .compound, { explanation := "Grammatical support." }
        | VERB
          | VERB "inspect" => model inspect : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "First action." }
          | CCONJ "and"
          | VERB "regulate" .conj => model regulate : ObjectId := ⟨"fixture.regulate"⟩ => { explanation := "Second action." }

private def database : Option (Registry Edition) :=
  archive [fixture] editionFamily.reference? [.enactedinitial] (fun k _ =>
    if k == fixture.key `administer then some (1,"1","Agencyoverentitiesunderlawperforminspectandregulate")
    else if k == fixture.key `distinctBranches then
      some (2,"1","Agencypublishnoticesandoverentitiesperforminspectandregulate") else none)

private def check (owner : Lean.Name) : Bool := (show Option Bool from do
  let db ← database
  let key := fixture.key owner
  let s ← (db.atEdition key .enactedinitial).toOption
  let g ← field s (owner ++ `actions)
  let a ← field s (owner ++ `inspect)
  let b ← field s (owner ++ `regulate)
  for v in [a,b] do
    let content ← (v.predicateContentFor none).toOption
    let subject ← content.subject
    let target ← content.object
    guard (subject.objectId.toOption == some (oid "agency") &&
      target.objectId.toOption == some (oid "entities") &&
      target.node.row.grammar.dependency == some .obl &&
      g.node.start ≤ v.id && v.id ≤ g.id)
    let ownerPart ← target.parent?
    let some (prep,theme) := ownerPart.adposition .obl | none
    guard (theme.id == target.id &&
      prep.binding.bind (·.meaning) == some (.participantRole .theme))
    if owner == `administer then
      let [scope] := content.obliques | none
      let some (under,basis) := scope.adposition .obl | none
      guard (under.binding.bind (·.meaning) == some (.legalBasis .sourceRequired) &&
        basis.identity == some (oid "law"))
      let p ← v.predication.toOption
      let [member] ← p.targets.toOption | none
      let [obs] ← (member.participationDemands (1 : Nat)).toOption | none
      let report ← obs.qualifiedParticipationReport .established (oid "agency") [(obs,.established)]
      guard (report.applicability.and report.observed == .established)
    else guard content.obliques.isEmpty
  let relevant := s.record.tree.index.nodes.toList.zipIdx.filter fun (node,_) =>
    if owner == `administer then node.row.shape == .token "perform"
    else node.row.grammar.dependency == some .cc && node.row.shape == .token "and"
  let [(_,id)] := relevant | none
  let corrupted ← selectedEdit s (fun i row =>
    if i == id then {row with grammar.dependency := some .obj} else row)
  let changed ← (corrupted.atEdition key .enactedinitial).toOption
  for name in [`inspect,`regulate] do
    let verb ← field changed (owner ++ name)
    guard ((verb.predicateContentFor none).toOption.isNone)
  return true).getD false
#guard check `administer
#guard check `distinctBranches

-- One actual subject is preserved by the same native predication reader.
def oneSubject : Bool := (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `administer) .enactedinitial).toOption
  for name in [`administer.inspect,`administer.regulate] do
    let v ← field s name
    let p ← v.predication.toOption
    let subjects ← p.subjectMembers.toOption
    guard (identities subjects == some [oid "agency"])
  return true).getD false
#guard oneSubject

-- One actual verbal group may receive direct clause arguments. Two
-- independent unmarked governors are not a substitute for that group.
formalized_article directClauseFixture retained_from .enactedinitial where
  | S directGroup source 3 "1"
    | NOUN "Agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual expressed agency." }
    | ADP .adjunction .obl
      | ADP "under" => model basis : CnLaw.NormativeBasis := .sourceRequired => { explanation := "Statutory basis marker." }
      | NOUN "law" .obl => model law : ObjectId := ⟨"fixture.law"⟩ => { explanation := "Actual legal basis." }
    | VERB model duty : NKind := .duty
      | VERB "inspect" => model inspect : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual inspection predicate." }
      | CCONJ "and"
      | VERB "regulate" .conj => model regulate : ObjectId := ⟨"fixture.regulate"⟩ => { explanation := "Actual regulatory predicate." }
    | NOUN "entities" .obj => model entities : ObjectId := ⟨"fixture.entities"⟩ => { explanation := "Actual inspection target." }
  | S competingGovernors source 3 "2"
    | NOUN "Agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual expressed agency." }
    | VERB "inspect" => model inspect : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual inspection predicate." }
    | VERB "regulate" => model regulate : ObjectId := ⟨"fixture.regulate"⟩ => { explanation := "Actual regulatory predicate." }
    | NOUN "entities" .obj => model entities : ObjectId := ⟨"fixture.entities"⟩ => { explanation := "Actual inspection target." }

  | S independentGovernors source 3 "3"
    | NOUN "Agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual expressed agency." }
    | VERB
      | VERB "inspect" => model inspect : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual inspection predicate." }
      | NOUN "entities" .obj => model entities : ObjectId := ⟨"fixture.entities"⟩ => { explanation := "Actual inspection target." }
    | VERB
      | VERB "publish" => model publish : ObjectId := ⟨"fixture.publish"⟩ => { explanation := "Actual publication predicate." }
      | NOUN "notices" .obj => model notices : ObjectId := ⟨"fixture.notices"⟩ => { explanation := "Actual publication target." }
  | S explicitGovernors source 3 "4"
    | NOUN "Agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual expressed agency." }
    | VERB
      | VERB "inspect" => model inspect : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual inspection predicate." }
      | NOUN "entities" .obj => model entities : ObjectId := ⟨"fixture.entities"⟩ => { explanation := "Actual inspection target." }
    | CCONJ "and"
    | VERB .conj
      | VERB "publish" => model publish : ObjectId := ⟨"fixture.publish"⟩ => { explanation := "Actual publication predicate." }
      | NOUN "notices" .obj => model notices : ObjectId := ⟨"fixture.notices"⟩ => { explanation := "Actual publication target." }

  | S localClauses source 3 "5"
    | S
      | NOUN "Agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual expressed agency." }
      | VERB "inspect" => model inspect : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual inspection predicate." }
      | NOUN "entities" .obj => model entities : ObjectId := ⟨"fixture.entities"⟩ => { explanation := "Actual inspection target." }
    | PUNCT ";"
    | S
      | NOUN "Council" .nsubj => model council : ObjectId := ⟨"fixture.council"⟩ => { explanation := "Actual expressed council." }
      | VERB "publish" => model publish : ObjectId := ⟨"fixture.publish"⟩ => { explanation := "Actual publication predicate." }
      | NOUN "notices" .obj => model notices : ObjectId := ⟨"fixture.notices"⟩ => { explanation := "Actual publication target." }

private def directClauseCheck : Bool := (show Option Bool from do
  let good := directClauseFixture.key `directGroup
  let bad := directClauseFixture.key `competingGovernors
  let db ← archive [directClauseFixture] editionFamily.reference? [.enactedinitial] (fun k _ =>
    if k == good then some (3,"1","Agencyunderlawinspectandregulateentities")
    else if k == bad then some (3,"2","Agencyinspectregulateentities")
    else if k == directClauseFixture.key `independentGovernors then
      some (3,"3","Agencyinspectentitiespublishnotices")
    else if k == directClauseFixture.key `explicitGovernors then
      some (3,"4","Agencyinspectentitiesandpublishnotices")
    else if k == directClauseFixture.key `localClauses then
      some (3,"5","Agencyinspectentities;Councilpublishnotices") else none)
  let actual ← (db.atEdition good .enactedinitial).toOption
  let other ← (db.atEdition bad .enactedinitial).toOption
  for name in [`inspect,`regulate] do
    let v ← field actual (`directGroup ++ name)
    let f ← (v.predicateContentFor none).toOption
    let some subject := f.subject | none
    let some object := f.object | none
    let some modality := f.modal | none
    let [under] := f.obliques | none
    let some (prep,law) := under.adposition .obl | none
    guard (subject.objectId.toOption == some (oid "agency") &&
      object.objectId.toOption == some (oid "entities") &&
      modality.modality == some .duty &&
      prep.binding.bind (·.meaning) == some (.legalBasis .sourceRequired) &&
      law.objectId.toOption == some (oid "law"))
    let wrong ← field other (`competingGovernors ++ name)
    let .error .conflict := wrong.predicateContentFor none | none
  let unsupported ← (db.atEdition (directClauseFixture.key `independentGovernors) .enactedinitial).toOption
  let coordinated ← (db.atEdition (directClauseFixture.key `explicitGovernors) .enactedinitial).toOption
  for (name,target) in [(`inspect,"entities"),(`publish,"notices")] do
    let wrong ← field unsupported (`independentGovernors ++ name)
    let .error .conflict := wrong.predicateContentFor none | none
    let good ← field coordinated (`explicitGovernors ++ name)
    let frame ← good.predication.toOption
    guard (frame.subject.objectId.toOption == some (oid "agency") &&
      frame.object.objectId.toOption == some (oid target))
  -- Two actual finite clauses retain their own expressed subjects.
  let localClauses ← (db.atEdition (directClauseFixture.key `localClauses) .enactedinitial).toOption
  for (name,actor,target) in [(`inspect,"agency","entities"),(`publish,"council","notices")] do
    let v ← field localClauses (`localClauses ++ name)
    let frame ← v.predication.toOption
    guard (frame.subject.objectId.toOption == some (oid actor) &&
      frame.object.objectId.toOption == some (oid target))
  return true).getD false
#guard directClauseCheck
end DirectSupportedPredicateGroup

namespace PredicateParticipation
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "predicate-participation" titled "Independent participant evidence" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S providers source 1 "1"
    | NOUN .nsubj
      | NOUN "Agency" => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "First provider." }
      | CCONJ "and"
      | NOUN "Community" .conj => model community : ObjectId := ⟨"fixture.community"⟩ => { explanation := "Second provider." }
    | VERB as actions model duty : NKind := .duty
      | VERB
        | VERB "maintain" => model maintain : ObjectId := ⟨"fixture.maintain"⟩ => { explanation := "First action." }
        | NOUN "parks" .obj => model parks : ObjectId := ⟨"fixture.parks"⟩ => { explanation := "First target." }
      | CCONJ "and"
      | VERB .conj
        | VERB "repair" => model repair : ObjectId := ⟨"fixture.repair"⟩ => { explanation := "Second action." }
        | NOUN "roads" .obj => model roads : ObjectId := ⟨"fixture.roads"⟩ => { explanation := "Second target." }

private def check : Bool := (show Option Bool from do
  let key := fixture.key `providers
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial] (fun k _ =>
    if k == key then some (1,"1","AgencyandCommunitymaintainparksandrepairroads") else none)
  let s ← (db.atEdition key .enactedinitial).toOption
  let maintain ← field s `providers.maintain
  let repair ← field s `providers.repair
  let first ← maintain.predication.toOption
  let second ← repair.predication.toOption
  for p in [first,second] do
    guard (p.modality == some .duty &&
      (← identities (← p.subjectMembers.toOption)) == [oid "agency",oid "community"])
  let a ← (first.participationDemands (1 : Nat)).toOption
  let b ← (second.participationDemands (1 : Nat)).toOption
  let [p1,p2,r1,r2] := a ++ b | none
  let payload := fun k : FactKey Nat => match k.role with
    | .participation p => some (p.subject.identity,p.predicate.identity,p.target.identity)
    | _ => none
  guard ((a ++ b).map payload ==
    [some (.object (oid "agency"),some (oid "maintain"),.object (oid "parks")),
     some (.object (oid "community"),some (oid "maintain"),.object (oid "parks")),
     some (.object (oid "agency"),some (oid "repair"),.object (oid "roads")),
     some (.object (oid "community"),some (oid "repair"),.object (oid "roads"))])
  let facts := [(p1,.established),(r2,.negated)]
  let reports ← ([p1,p2,r1,r2].zip [.negated,.negated,.established,.established]).mapM
    (fun (k,scope) => k.participationReport scope facts)
  guard (reports.map (fun r => (r.applicability,r.observed)) ==
    [(.negated,.established),(.negated,.undetermined),(.established,.undetermined),(.established,.negated)])
  -- The actual two-subject coordination cannot be interpreted as one actor.
  let .error .conflict := first.subject.nominalStructure | none
  let bad ← selectedEdit s (fun _ row => if row.grammar.dependency == some .nsubj then
    {row with grammar.dependency := some .obj} else row)
  let changed ← (bad.atEdition key .enactedinitial).toOption
  let v ← field changed `providers.maintain
  guard (v.predication.toOption.isNone)
  return true).getD false
#guard check
#guard DirectSupportedPredicateGroup.oneSubject
end PredicateParticipation

namespace PredicativeQualification
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "predicative-qualification" titled "Nested qualification evidence" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S services source 1 "1"
    | NOUN .nsubj
      | NOUN "Agency" => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "First provider." }
      | CCONJ "and"
      | NOUN "Community" .conj => model community : ObjectId := ⟨"fixture.community"⟩ => { explanation := "Second provider." }
    | VERB as development
      | VERB "develop" => model duty : NKind := .duty => { explanation := "The genuine duty." }
      | NOUN .obj
        | NOUN "facilities" => model facilities : ObjectId := ⟨"fixture.facilities"⟩ => { explanation := "One actual object." }
        | S .adjunction .acl
          | NOUN "workers" .nsubj => model workers : ObjectId := ⟨"fixture.workers"⟩ => { explanation := "The embedded subject." }
          | VERB as purposes
            | VERB "rest" => model rest : ObjectId := ⟨"fixture.rest"⟩ => { explanation := "First purpose." }
            | CCONJ "and"
            | VERB "recover" .conj => model recover : ObjectId := ⟨"fixture.recover"⟩ => { explanation := "Second purpose." }

private def check : Bool := (show Option Bool from do
  let key := fixture.key `services
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial] (fun k _ =>
    if k == key then some (1,"1","AgencyandCommunitydevelopfacilitiesworkersrestandrecover") else none)
  let s ← (db.atEdition key .enactedinitial).toOption
  let develop ← field s `services.duty
  let frame ← develop.predication.toOption
  let keys ← (frame.participationDemands (1 : Nat)).toOption
  let [first,_second,_third,fourth] := keys | none
  let mut positions := []
  for key in keys do
    let .participation p := key.role | none
    let [rel] := p.relative | none
    guard (p.target.identity == .object (oid "facilities") &&
      rel.actual.subject.map (·.identity) == some (oid "workers") &&
      p.predicate.identity.isNone)
    positions := positions ++ [(p.target.occurrence,rel.actual.predicate.occurrence,
      rel.actual.predicate.identity,p.subject.identity)]
  guard ((positions.map (·.1)).eraseDups.length == 1 &&
    (positions.map (·.2.1)).eraseDups.length == 2 &&
    positions.map (fun p => (p.2.2.1,p.2.2.2)) ==
      [(some (oid "rest"),.object (oid "agency")),(some (oid "rest"),.object (oid "community")),
       (some (oid "recover"),.object (oid "agency")),(some (oid "recover"),.object (oid "community"))])
  let facts := [(first,.established),(fourth,.negated)]
  let reports ← (keys.zip [.negated,.negated,.established,.established]).mapM
    (fun (k,scope) => k.participationReport scope facts)
  guard (reports.map (fun p => (p.applicability,p.observed)) ==
    [(.negated,.established),(.negated,.undetermined),(.established,.undetermined),(.established,.negated)])
  let bad ← selectedEdit s (fun _ row =>
    if row.grammar.dependency == some .acl then {row with grammar.dependency := some .obj} else row)
  let changed ← (bad.atEdition key .enactedinitial).toOption
  let v ← field changed `services.duty
  guard ((v.predication >>= fun p => p.participationDemands (1 : Nat)).toOption.isNone)
  -- A manually supplied observation without the actual relative argument is not the selected evidence.
  let .participation p := first.role | none
  let corrupt : FactKey Nat := {first with role := .participation {p with relative := []}}
  guard (first.read [(corrupt,.established)] == .undetermined)
  return true).getD false
#guard check
end PredicativeQualification

namespace ConditionalClausalPredicates
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "conditional-clausal" titled "Independent comparative case evidence" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S benefits source 1 "1"
    | NOUN "Agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Governing actor." }
    | VERB as requirement
      | VERB "ensures" => model duty : NKind := .duty => { explanation := "The actual duty." }
      | S .ccomp as content
        | NOUN .nsubj
          | NOUN "applicants" => model applicants : ObjectId := ⟨"fixture.applicants"⟩ => { explanation := "First category." }
          | CCONJ "and"
          | NOUN "residents" .conj => model residents : ObjectId := ⟨"fixture.residents"⟩ => { explanation := "Second category." }
        | VERB
          | VERB .adjunction .advcl as eligibility condition
            | SCONJ "when", { explanation := "The eligibility predicate is a condition." }
            | VERB "showing" => model showProof : ObjectId := ⟨"fixture.showProof"⟩ => { explanation := "The actual premise." }
            | NOUN "certificates" .obj => model certificate : ObjectId := ⟨"fixture.certificate"⟩ => { explanation := "The evidence object." }
          | VERB
            | VERB "receive" => model receive : ObjectId := ⟨"fixture.receive"⟩ => { explanation := "The actual content action." }
            | NOUN "aid" .obj => model aid : ObjectId := ⟨"fixture.aid"⟩ => { explanation := "The content object." }

private def check (wrongRole : Bool) : Bool := (show Option Bool from do
  let key := fixture.key `benefits
  let db ← archive [fixture] editionFamily.reference? [.enactedinitial] (fun k _ =>
    if k == key then some (1,"1","Agencyensuresapplicantsandresidentswhenshowingcertificatesreceiveaid") else none)
  let s ← (db.atEdition key .enactedinitial).toOption
  let receive ← field s `benefits.receive
  let frame ← receive.predication.toOption
  let gov ← frame.governor
  let some principal := gov.principal | none
  guard (frame.modality == some .duty && principal.objectId.toOption == some (oid "agency") &&
    identities (← frame.subjectMembers.toOption) == some [oid "applicants",oid "residents"] &&
    frame.object.objectId.toOption == some (oid "aid"))
  let certificate ← field s `benefits.certificate
  let db' ← if wrongRole then selectedEdit s (fun id row =>
    if id == certificate.id then {row with grammar.dependency := some .advmod} else row) else some db
  let chosen ← (db'.atEdition key .enactedinitial).toOption
  let condition ← field chosen `benefits.eligibility
  let receive ← field chosen `benefits.receive
  let frame ← receive.predication.toOption
  let [premise] ← condition.conditionalPredications.toOption | none
  guard (premise.predicate.objectId.toOption == some (oid "showProof") &&
    premise.subject.isNone &&
    premise.object.bind (fun c => c.objectId.toOption) ==
      (if wrongRole then none else some (oid "certificate")))
  let [target] ← frame.targets.toOption | none
  let keys ← (target.participationDemands (1 : Nat)).toOption
  let [left,right] := keys | none
  let subjects ← frame.subjectMembers.toOption
  let members ← identities subjects
  let some input := condition.node.row.input | none
  let premiseKey := (premise.observationDemand (1 : Nat)).toOption
  guard (target.modifiers.any (·.id == condition.id) &&
    premiseKey.isSome == !wrongRole)
  let values := [FactStatus.established,.negated,.undetermined]
  for a in values do
    for r in values do
      for p in values do
        for v in values do
          let evidence : Observations Nat := [(left,v),(right,v)] ++
            (premiseKey.toList.map fun key => (key,p))
          let read := fun name => if name == input then
              (premiseKey.map (·.read evidence)).getD .undetermined
            else .undetermined
          let assessment ← (target.conditionAssessment read).toOption
          let audience := FactStatus.all (members.map fun id => if id == oid "applicants" then a
            else if id == oid "residents" then r else .undetermined)
          let scope := audience.and assessment.status
          let expected := (a.and r).and (if wrongRole then .undetermined else p)
          let l ← left.participationReport scope evidence
          let q ← right.participationReport scope evidence
          guard (assessment.observations.map Prod.fst == [input] &&
            l.applicability == expected && q.applicability == expected &&
            l.observed == v && q.observed == v)
  return true).getD false
#guard check false
#guard check true
end ConditionalClausalPredicates

namespace NativeAdpositionalNominalGeometry
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
open AuthoringFixtureSupport
edition_family for registered "native-adpositional-nominal" titled "Native adpositional nominal geometry" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S directed source 1 "1"
    | NOUN as frames
      | ADP .adjunction .nmod
        | ADP "against", { explanation := "Grammatical marker of the nominal target." }
        | NOUN .obl
          | DET "any" .det => model scope : ScopeQuantifier := .universal => { explanation := "Actual quantified domain." }
          | NOUN "group" => model group : ObjectId := ⟨"fixture.group"⟩ => { explanation := "Only this target." }
        , { description := "Applies separately to both acts.", adjunctDistribution := .distributive }
      | NOUN
        | NOUN "discrimination" => model discriminate : ObjectId := ⟨"fixture.discrimination"⟩ => { explanation := "First act." }
        | CCONJ "and"
        | NOUN .conj
          | NOUN "office" .nmod => model office : ObjectId := ⟨"fixture.office"⟩ => { explanation := "Local modifier only." }
          | NOUN "coercion" => model coerce : ObjectId := ⟨"fixture.coercion"⟩ => { explanation := "Second act." }
  | S collective source 1 "2"
    | NOUN as frames
      | ADP .adjunction .nmod
        | ADP "against", { explanation := "Grammatical marker of the nominal target." }
        | NOUN .obl
          | DET "any" .det => model scope : ScopeQuantifier := .universal => { explanation := "Actual quantified domain." }
          | NOUN "group" => model group : ObjectId := ⟨"fixture.group"⟩ => { explanation := "Only this target." }
        , { description := "Applies separately to both acts.", adjunctDistribution := .collective }
      | NOUN
        | NOUN "discrimination" => model discriminate : ObjectId := ⟨"fixture.discrimination"⟩ => { explanation := "First act." }
        | CCONJ "and"
        | NOUN .conj
          | NOUN "office" .nmod => model office : ObjectId := ⟨"fixture.office"⟩ => { explanation := "Local modifier only." }
          | NOUN "coercion" => model coerce : ObjectId := ⟨"fixture.coercion"⟩ => { explanation := "Second act." }

private def db := AuthoringFixtureSupport.archive [fixture] editionFamily.reference? articleOrdinals.editions
  (fun id _ => if id == fixture.key `directed then some (1,"1","againstanygroupdiscriminationandofficecoercion")
    else if id == fixture.key `collective then some (1,"2","againstanygroupdiscriminationandofficecoercion") else none)

private def adpositionalChecks : Bool := (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (fixture.key `directed) .enactedinitial).toOption
  let frames ← AuthoringFixtureSupport.field s `directed.frames
  let actualGroup ← frames.projectedGroup
  let [first,second] := actualGroup.members | none
  let [scope] := actualGroup.modifiers | none
  let group ← AuthoringFixtureSupport.field s `directed.group
  let office ← AuthoringFixtureSupport.field s `directed.office
  let quantifier ← AuthoringFixtureSupport.field s `directed.scope
  let (head,complement) ← scope.adposition .obl
  guard (head.spelling == "against" && (← complement.nominalHead.toOption).id == group.id &&
    quantifier.binding.bind (·.meaning) == some (.quantifier .universal))
  let [aScope] ← actualGroup.modifiersFor first | none
  let [bScope] ← actualGroup.modifiersFor second | none
  let (aHead,aLocal) ← first.nominalStructure.toOption
  let (bHead,bLocal) ← second.nominalStructure.toOption
  guard (aHead.identity == some ⟨"fixture.discrimination"⟩ && bHead.identity == some ⟨"fixture.coercion"⟩ &&
    aLocal.isEmpty && bLocal.map (·.id) == [office.id] && aScope.id == scope.id && bScope.id == scope.id &&
    group.identity == some ⟨"fixture.group"⟩ && office.identity == some ⟨"fixture.office"⟩ &&
    office.node.row.grammar.dependency == some .nmod && aScope.node.row.grammar.dependency == some .nmod)
  -- The original path [0,0,1,1] identifies the same group head, not a
  -- matching text from another member. Follow the actual immediate children.
  let root ← Cursor.at? s (s.record.tree.index.nodes.size - 1)
  let a ← (← root.children)[0]?
  let b ← (← a.children)[0]?
  let c ← (← b.children)[1]?
  let d ← (← c.children)[1]?
  guard (a.id == frames.id && b.id == scope.id && c.id == complement.id && d.id == group.id)
  let some parts := scope.children | none
  let labels := parts.map (·.node.row.grammar)
  let scopeLabel := scope.node.row.grammar
  let nounLabel := complement.node.row.grammar
  let badRole := labels.map fun label => if label.dependency == some .obl then {label with dependency := some .obj} else label
  guard ((AdpositionalProjection.fromCategories? (fun c : Label => some c.category) (·.dependency) scopeLabel badRole .obl).isNone &&
    (AdpositionalProjection.fromCategories? (fun c : Label => some c.category) (·.dependency) scopeLabel (labels ++ [{nounLabel with dependency := some .iobj}]) .obl).isNone)
  let changed := s.record.tree.rows.zipIdx.map fun (row,id) => if id == complement.id then
    {row with grammar := {row.grammar with dependency := some .obj}} else row
  let certified ← certify changed
  guard (certified.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let different ← (db.atEdition (fixture.key `collective) .enactedinitial).toOption
  let other ← AuthoringFixtureSupport.field different `collective.frames
  let collectiveGroup ← other.projectedGroup
  let [shared] := collectiveGroup.modifiers | none
  return s.record.site.source.quotation == different.record.site.source.quotation &&
    shared.node.row.grammar.distribution == .collective && collectiveGroup.members.length == 2 &&
    collectiveGroup.members.all (fun m => (collectiveGroup.modifiersFor m).any List.isEmpty)).getD false
#guard adpositionalChecks
end NativeAdpositionalNominalGeometry

namespace NativeSharedConditionGeometry
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open AuthoringFixtureSupport
edition_family for registered "shared-condition-geometry" titled "Shared condition geometry" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S directing source 1 "1"
    | VERB
      | VERB "prohibit" => model prohibition : NKind := .prohibition => { explanation := "Legal effect." }
      | NOUN .obj as rule
        | ADP .adjunction .nmod condition audience
          | ADP "against", { explanation := "Grammar-only target preposition." }
          | NOUN .obl
            | DET "any" .det => model scope : ScopeQuantifier := .universal => { explanation := "Actual domain." }
            | NOUN "group" => model audience : ObjectId := ⟨"fixture.audience"⟩ => { explanation := "Actual shared target." }
          , { description := "Shared target.", adjunctDistribution := .distributive }
        | NOUN .any as alternatives condition
          | NOUN "abuse" => model abuse : ObjectId := ⟨"fixture.abuse"⟩ => { explanation := "First act." }
          | CCONJ "or"
          | NOUN "coercion" .conj => model coercion : ObjectId := ⟨"fixture.coercion"⟩ => { explanation := "Second act." }
  | S relative source 1 "2"
    | VERB
      | VERB "prohibit" => model prohibition : NKind := .prohibition => { explanation := "Legal effect." }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB .any as rule
            | VERB condition disturb
              | VERB "disturb" => model disturb : ObjectId := ⟨"fixture.disturb"⟩ => { explanation := "First conduct." }
              | NOUN "order" .obj => model order : ObjectId := ⟨"fixture.order"⟩ => { explanation := "First object." }
            | CCONJ "or"
            | VERB .conj condition harm
              | VERB "harm" => model harm : ObjectId := ⟨"fixture.harm"⟩ => { explanation := "Second conduct." }
              | NOUN "health" .obj => model health : ObjectId := ⟨"fixture.health"⟩ => { explanation := "Second object." }
          | PART "that", { explanation := "Restrictive attachment." }
        | NOUN "conduct" => model conduct : ObjectId := ⟨"fixture.conduct"⟩ => { explanation := "Actual common nominal head." }
  | S wrongRelative source 1 "3"
    | VERB
      | VERB "prohibit" => model prohibition : NKind := .prohibition => { explanation := "Legal effect." }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB .any as rule
            | VERB condition disturb
              | VERB "disturb" => model disturb : ObjectId := ⟨"fixture.disturb"⟩ => { explanation := "First conduct." }
              | NOUN "order" .obj => model order : ObjectId := ⟨"fixture.order"⟩ => { explanation := "First object." }
            | CCONJ "or"
            | VERB .conj condition harm
              | VERB "harm" => model harm : ObjectId := ⟨"fixture.harm"⟩ => { explanation := "Second conduct." }
              | NOUN "health" .iobj => model health : ObjectId := ⟨"fixture.health"⟩ => { explanation := "Second object." }
          | PART "that", { explanation := "Restrictive attachment." }
        | NOUN "conduct" => model conduct : ObjectId := ⟨"fixture.conduct"⟩ => { explanation := "Actual common nominal head." }

private def db := AuthoringFixtureSupport.archive [fixture] editionFamily.reference? articleOrdinals.editions
  (fun id _ => if id == fixture.key `directing then some (1,"1","prohibitagainstanygroupabuseorcoercion")
    else if id == fixture.key `relative then some (1,"2","prohibitdisturborderorharmhealththatconduct")
    else if id == fixture.key `wrongRelative then some (1,"3","prohibitdisturborderorharmhealththatconduct") else none)
private def states := [FactStatus.established,.negated,.undetermined]
private def directingChecks : Bool := (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (fixture.key `directing) .enactedinitial).toOption
  let verb ← AuthoringFixtureSupport.field s `directing.prohibition
  let frame ← (verb.predicateContentFor none).toOption
  let rule ← (query s `directing.rule).toOption
  let .ok plan := interpret rule | none
  guard (frame.modal.bind Cursor.modality == some .prohibition && frame.subject.isNone && frame.object.any (·.id == rule.id) &&
    plan.inputs == [`directing.audience,`directing.abuse,`directing.coercion])
  let [first,second] ← frame.targets.toOption | none
  let [scope] := first.modifiers | none
  guard (second.modifiers.map (·.id) == [scope.id] && first.nominalAttachments.map (·.id) == [scope.id] && second.nominalAttachments.map (·.id) == [scope.id] &&
    scope.node.row.grammar.dependency == some .nmod && scope.node.row.grammar.distribution == .distributive &&
    first.head.identity == some ⟨"fixture.abuse"⟩ && second.head.identity == some ⟨"fixture.coercion"⟩ && first.head.id != second.head.id)
  let (_,audience) ← scope.adposition .obl
  let actual ← AuthoringFixtureSupport.field s `directing.audience
  guard ((← audience.nominalHead.toOption).id == actual.id && actual.identity == some ⟨"fixture.audience"⟩)
  let op ← verb.predicateOccurrence.toOption
  let a ← first.head.objectOccurrence.toOption
  let b ← second.head.objectOccurrence.toOption
  let shared : FactKey Nat := ⟨s.record.site,actual.id,0,.state ⟨"case.directed"⟩ ⟨"fixture.audience"⟩⟩
  let conduct1 : FactKey Nat := ⟨s.record.site,a.occurrence,0,.predicateObservation ⟨none,op,a,[],none⟩⟩
  let conduct2 : FactKey Nat := ⟨s.record.site,b.occurrence,0,.predicateObservation ⟨none,op,b,[],none⟩⟩
  let compiled ← (bindConditionObservations plan [(`directing.audience,shared),(`directing.abuse,conduct1),(`directing.coercion,conduct2)]).toOption
  guard (conduct1.read [(conduct2,.established)] == .undetermined && shared.read [(conduct1,.established)] == .undetermined)
  return states.all fun audience => states.all fun first => states.all fun second =>
    compiled.evaluate [(shared,audience),(conduct1,first),(conduct2,second)] == audience.and (first.or second)).getD false
#guard directingChecks

private def relativeChecks : Bool := (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (fixture.key `relative) .enactedinitial).toOption
  let verb ← AuthoringFixtureSupport.field s `relative.prohibition
  let outer ← (verb.predicateContentFor none).toOption
  let some target := outer.object | none
  let conduct ← AuthoringFixtureSupport.field s `relative.conduct
  let (head,attachments) ← target.nominalStructure.toOption
  let [acl] := attachments | none
  let [first,second] ← acl.relativePredications.toOption | none
  let h ← (query s `relative.rule).toOption
  let .ok plan := interpret h | none
  let order ← AuthoringFixtureSupport.field s `relative.order
  let health ← AuthoringFixtureSupport.field s `relative.health
  guard (outer.modal.bind Cursor.modality == some .prohibition && head.id == conduct.id &&
    acl.node.row.grammar.dependency == some .acl &&
    first.predicate.identity == some ⟨"fixture.disturb"⟩ && second.predicate.identity == some ⟨"fixture.harm"⟩ &&
    first.object.any (·.id == order.id) && second.object.any (·.id == health.id) &&
    first.subject.isNone && second.subject.isNone && plan.inputs == [`relative.disturb,`relative.harm])
  let f ← first.predicate.predicateOccurrence.toOption
  let g ← second.predicate.predicateOccurrence.toOption
  let o ← order.objectOccurrence.toOption
  let hlt ← health.objectOccurrence.toOption
  let d : FactKey Nat := ⟨s.record.site,first.predicate.id,0,.predicateObservation ⟨none,f,o,[],none⟩⟩
  let h : FactKey Nat := ⟨s.record.site,second.predicate.id,0,.predicateObservation ⟨none,g,hlt,[],none⟩⟩
  let compiled ← (bindConditionObservations plan [(`relative.disturb,d),(`relative.harm,h)]).toOption
  guard (compiled.evaluate [(d,.negated),(h,.established)] == .established &&
    d.read [(h,.established)] == .undetermined && states.all fun a => states.all fun b => compiled.evaluate [(d,a),(h,b)] == a.or b)
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) => if i == health.id then {row with grammar := {row.grammar with dependency := some .iobj}} else row
  let cert ← certify changed
  guard (cert.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let bad ← (db.atEdition (fixture.key `wrongRelative) .enactedinitial).toOption
  let badVerb ← AuthoringFixtureSupport.field bad `wrongRelative.prohibition
  let badOuter ← (badVerb.predicateContentFor none).toOption
  let some badTarget := badOuter.object | none
  let (_,badAttachments) ← badTarget.nominalStructure.toOption
  let [badAcl] := badAttachments | none
  let [badFirst,badSecond] ← badAcl.relativePredications.toOption | none
  let badHit ← (query bad `wrongRelative.rule).toOption
  let .ok badPlan := interpret badHit | none
  let badF ← badFirst.predicate.predicateOccurrence.toOption
  let some badOrder := badFirst.object | none
  let badO ← badOrder.objectOccurrence.toOption
  let badKey : FactKey Nat := ⟨bad.record.site,badFirst.predicate.id,0,.predicateObservation ⟨none,badF,badO,[],none⟩⟩
  let badCompiled := bindConditionObservations badPlan [(`wrongRelative.disturb,badKey)]
  return badSecond.object.isNone && s.record.site.source.quotation == bad.record.site.source.quotation &&
    badCompiled.toOption.isNone).getD false
#guard relativeChecks
end NativeSharedConditionGeometry

namespace NativeInstrumentalObservation
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "native-instrumental-observation" titled "Native instrumental observation" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S exercise source 1 "1"
      ({ conclusion := "Joint actions.", scopeNote := "Actual instrumental and noninstrumental contexts." })
    | NOUN .nsubj
      | NOUN "agencies" => model agencies : ObjectId := ⟨"fixture.agencies"⟩ => { explanation := "First actual actor." }
      | CCONJ "and"
      | NOUN "councils" .conj => model councils : ObjectId := ⟨"fixture.councils"⟩ => { explanation := "Second actual actor." }
    | ADP .adjunction .advcl
      | ADP "through" => model channel : ArgumentStructure.ThetaRole := .instrument => { explanation := "Instrumental." }
      | VERB .xcomp
        | VERB
          | VERB "reviewing" => model review : ObjectId := ⟨"fixture.review"⟩ => { explanation := "Review filed items." }
          | CCONJ "and"
          | VERB "auditing" .conj => model audit : ObjectId := ⟨"fixture.audit"⟩ => { explanation := "Independent action." }
        | NOUN "files" .obj => model files : ObjectId := ⟨"fixture.files"⟩ => { explanation := "Shared argument." }
        , { description := "Shared actual actor control.", controlledSubject := true }
    | ADP .adjunction .advcl
      | ADP "after"
      | VERB .xcomp
        | VERB "receiving" => model receive : ObjectId := ⟨"fixture.receive"⟩ => { explanation := "Not an instrumental channel." }
        | NOUN "applications" .obj => model applications : ObjectId := ⟨"fixture.applications"⟩ => { explanation := "Actual noninstrumental object." }
        , { description := "Temporal adjunct.", controlledSubject := true }
    | VERB "protect" => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Main action." }
    | NOUN .obj
      | NOUN "records" => model records : ObjectId := ⟨"fixture.records"⟩ => { explanation := "First governing target." }
      | CCONJ "and"
      | NOUN "rights" .conj => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "Second governing target." }
  | S wrongControl source 1 "2"
      ({ conclusion := "Different actor.", scopeNote := "Independent actor not inherited." })
    | NOUN "agencies" .nsubj => model actor := exercise.agencies => { explanation := "Actual governing actor." }
    | ADP .adjunction .advcl
      | ADP "through" => model channel : ArgumentStructure.ThetaRole := .instrument => { explanation := "Instrumental." }
      | VERB .xcomp
        | NOUN "councils" .nsubj => model actor2 := exercise.councils => { explanation := "Different actor." }
        | VERB "reviewing" => model review := exercise.review => { explanation := "Explicit method." }
        | NOUN "files" .obj => model files := exercise.files => { explanation := "Actual target." }
    | VERB "protect" => model protect := exercise.protect => { explanation := "Main action." }
    | NOUN "records" .obj => model records := exercise.records => { explanation := "Actual governing target." }

private def db : Option (Registry Edition) :=
  archive [fixture] editionFamily.reference? articleOrdinals.editions fun key _ =>
    if key == fixture.key `exercise then some (1,"1","agenciesandcouncilsthroughreviewingandauditingfilesafterreceivingapplicationsprotectrecordsandrights")
    else if key == fixture.key `wrongControl then some (1,"2","agenciesthroughcouncilsreviewingfilesprotectrecords")
    else none

private def check (e : Edition) : Bool := (show Option Bool from do
  let registry ← db
  let s ← (registry.atEdition (fixture.key `exercise) e).toOption
  let main ← field s `exercise.protect
  let reviewing ← field s `exercise.review
  let auditing ← field s `exercise.audit
  let receive ← field s `exercise.receive
  let files ← field s `exercise.files
  let firstTarget ← field s `exercise.records
  let secondTarget ← field s `exercise.rights
  let agencies ← field s `exercise.agencies
  let councils ← field s `exercise.councils
  let a ← agencies.objectId.toOption
  let b ← councils.objectId.toOption
  let frame ← main.predication.toOption
  let methods ← frame.instrumentalComplements.toOption
  let actorMembers ← frame.subjectMembers.toOption
  guard (methods.map (·.predicate.id) == [reviewing.id,auditing.id] &&
    !(methods.map (·.predicate.id)).contains receive.id &&
    methods.all (fun m => m.subject.any (·.id == frame.subject.id) &&
      m.object.nominalHead.toOption.any (·.id == files.id)) &&
    actorMembers.map (·.id) == [agencies.id,councils.id])
  for actor in [a,b] do
    let rows ← (frame.instrumentalPathways (0 : Nat) actor).toOption
    let expected := [(firstTarget.id,reviewing.id,.established),(firstTarget.id,auditing.id,.negated),
      (secondTarget.id,reviewing.id,.undetermined),(secondTarget.id,auditing.id,.negated)]
    guard (rows.length == 4)
    for (row,(target,method,result)) in rows.zip expected do
      let .participation host := row.governing.role | none
      let .participation means := row.method.role | none
      let .instrumentalControl context := row.context.role | none
      guard (host.target.occurrence == target && means.predicate.occurrence == method &&
        means.target.occurrence == files.id && host.subject == means.subject &&
        means.subject.identity == .object actor && context.subject.asReference == means.subject &&
        context.governor == host.predicate && context.method == means.predicate)
      let facts := [(row.context,FactStatus.established),
        (row.method,if method == reviewing.id then .established else .negated),
        (row.governing,if target == firstTarget.id then .established else .undetermined)]
      let report ← row.report .established actor facts
      let unavailable ← row.report .established actor
        [(row.context,.negated),(row.method,.established),(row.governing,.established)]
      guard (report.applicability == .established && report.observed == result &&
        unavailable.applicability == .negated &&
        unavailable.applicability.and unavailable.observed == .negated)
  guard ((frame.instrumentalPathways (0 : Nat) ⟨"unrelated"⟩).toOption.any List.isEmpty)
  let bad ← (registry.atEdition (fixture.key `wrongControl) e).toOption
  let v ← field bad `wrongControl.protect
  let badFrame ← v.predication.toOption
  return (badFrame.instrumentalPathways (0 : Nat) a).toOption.isNone
  ).getD false
#guard articleOrdinals.editions.all check
end NativeInstrumentalObservation

namespace CoordinatedContextReading
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Organization CnLaw.Objects CnLaw.LegalModel AuthoringFixtureSupport
edition_family for registered "context-reading" titled "Context reading" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S governance source 1 "1"
      ({ conclusion := "Two coordinated clauses.", scopeNote := "The second clause does not name an actor." })
    | S as frames
      | S
        | NOUN "board" .nsubj => model board : ObjectId := ⟨"fixture.board"⟩ => { explanation := "First actor." }
        | VERB "maintains" => model maintain : ObjectId := ⟨"fixture.maintain"⟩ => { explanation := "Independent clause." }
        | NOUN "services" .obj => model services : ObjectId := ⟨"fixture.services"⟩ => { explanation := "Actual target." }
      | PUNCT ";"
      | S .conj
        | VERB
          | ADP .adjunction .obl through .enactedinitial
            | ADP "by" => model actorRole : ArgumentStructure.ThetaRole := .agent => { explanation := "Actual agent." }
            | NOUN .obl
              | DET "all" .det => model every : ScopeQuantifier := .universal => { explanation := "No single member can substitute for all." }
              | NOUN "workers" => model workers : ObjectId := ⟨"fixture.workers"⟩ => { explanation := "Earlier actual agent." }
            , { description := "Both actual actions share the agent scope.", adjunctDistribution := .distributive }
          | ADP .adjunction .obl retained_from .amendedlater
            , { description := "Alternative narrower scope.", adjunctDistribution := .distributive
                syntaxCandidates := [{
                  key := some `onlyFirst
                  fromTargets := [`bothActions]
                  target := `firstAction
                  reason := "Narrower possible attachment of the same legal basis." }] }
            | ADP "under" => model legalBasis : NormativeBasis := .sourceRequired => { explanation := "Actual shared statutory basis marker." }
            | NOUN "law" .obl => model law : ObjectId := ⟨"fixture.law"⟩ => { explanation := "Legal basis." }
          | VERB
            | VERB
              | VERB
                | VERB "elect" => model elect : ObjectId := ⟨"fixture.elect"⟩ => { explanation := "First action." }
                | NOUN "officers" .obj => model officers : ObjectId := ⟨"fixture.officers"⟩ => { explanation := "First target." }
                , { description := "Narrower target.", syntaxRef := some `firstAction }
              , { description := "Outer actual verbal projection with the same printed span." }
            | PUNCT ","
            | VERB .conj
              | VERB "decide" => model resolveIssue : ObjectId := ⟨"fixture.resolveIssue"⟩ => { explanation := "Second action." }
              | NOUN "issues" .obj => model issues : ObjectId := ⟨"fixture.issues"⟩ => { explanation := "Second target." }
            , { description := "Default shared target extent.", syntaxRef := some `bothActions }

formalized_article contrastFixture retained_from .enactedinitial where
  | S ordinary source 2 "1"
    | NOUN "board" .nsubj => model actor : ObjectId := ⟨"contrast.board"⟩ => { explanation := "Ordinary actor." }
    | VERB "reviews" => model action : ObjectId := ⟨"contrast.review"⟩ => { explanation := "Ordinary action." }
    | NOUN "files" .obj => model object : ObjectId := ⟨"contrast.files"⟩ => { explanation := "Actual object." }
  | S entitlement source 2 "2"
    | NOUN "board" .nsubj => model actor := ordinary.actor => { explanation := "Actual actor." }
    | AUX "may" .aux => model modality : NKind := .right => { explanation := "Independent right." }
    | VERB "review" => model action := ordinary.action => { explanation := "Actual action." }
    | NOUN "files" .obj => model object := ordinary.object => { explanation := "Actual object." }
  | S forbidden source 2 "3"
    | NOUN "board" .nsubj => model actor := ordinary.actor => { explanation := "Actual actor." }
    | AUX "must not" .aux => model modality : NKind := .prohibition => { explanation := "Explicit prohibition." }
    | VERB "review" => model action := ordinary.action => { explanation := "Actual action." }
    | NOUN "files" .obj => model object := ordinary.object => { explanation := "Actual object." }

private def db : Option (Registry Edition) :=
  archive [fixture,contrastFixture] editionFamily.reference? articleOrdinals.editions fun key e =>
    if key == fixture.key `governance then some (1,"1",
      if e == .enactedinitial then "boardmaintainsservices;byallworkerselectofficers,decideissues"
      else "boardmaintainsservices;underlawelectofficers,decideissues")
    else if key == contrastFixture.key `ordinary then some (2,"1","boardreviewsfiles")
    else if key == contrastFixture.key `entitlement then some (2,"2","boardmayreviewfiles")
    else if key == contrastFixture.key `forbidden then some (2,"3","boardmust notreviewfiles")
    else none

private def check (e : Edition) : Bool := (show Option Bool from do
  let registry ← db
  let s ← (registry.atEdition (fixture.key `governance) e).toOption
  let maintain ← field s `governance.maintain
  let elect ← field s `governance.elect
  let resolve ← field s `governance.resolveIssue
  let board ← field s `governance.board
  let frames ← [maintain,elect,resolve].mapM (fun verb => (verb.predicateContentFor none).toOption)
  let [a,b,c] := frames | none
  guard (frames.map (·.predicate.id) == [maintain.id,elect.id,resolve.id] &&
    a.subject.any (fun n => n.nominalHead.toOption.any (·.id == board.id)) &&
    b.subject.isNone && c.subject.isNone)
  let observations := fun choice evidence => do
    [maintain,elect,resolve].mapM fun verb => do
      let frame ← (verb.predicateContentFor choice).toOption
      let [target] ← frame.targets.toOption | none
      let (conduct,context) ← (target.observationDemands (0 : Nat)).toOption
      let facts := (conduct,FactStatus.established) :: context.map (fun (_,key) => (key,evidence))
      (target.observationStatus 0 .established facts).toOption
  let actual ← observations none (if e == .enactedinitial then .negated else .undetermined)
  guard (actual == (if e == .enactedinitial then [.established,.negated,.negated]
    else [.established,.undetermined,.undetermined]) &&
    (observations (some `unknown) .undetermined).isNone)
  if e == .enactedinitial then
    guard ((observations (some `onlyFirst) .undetermined).isNone)
  else
    guard (observations (some `onlyFirst) .undetermined ==
      some [.established,.undetermined,.established])
    let [choice] ← s.attachments.toOption | none
    let outer ← choice.target.parent?
    guard (choice.key == `onlyFirst && choice.target.id != outer.id &&
      choice.target.spelling == outer.spelling)
    let changed := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == choice.target.id then {row with grammar := {row.grammar with details :=
        {row.grammar.details with syntaxRefs := []}}}
      else if i == outer.id then {row with grammar := {row.grammar with details :=
        {row.grammar.details with syntaxRefs := [`firstAction]}}}
      else row
    let tree ← certify changed
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
    let replacement (key : ProvisionId) (edition : Edition) : Except Failure (Record Label Bindings) :=
      if key == fixture.key `governance && edition == e then .ok ⟨s.record.site,tree⟩ else registry.record key edition
    let alt : Registry Edition := {registry with record := replacement}
    let modified ← (alt.atEdition (fixture.key `governance) e).toOption
    let [shifted] ← modified.attachments.toOption | none
    guard (shifted.target.id != choice.target.id && shifted.target.id == outer.id &&
      shifted.target.spelling == choice.target.spelling)
    let noRoster ← selectedEdit s (fun i row =>
      if i == choice.host.id then {row with grammar.details.syntaxCandidates := []} else row)
    let absent ← (noRoster.atEdition (fixture.key `governance) e).toOption
    let absentVerb ← field absent `governance.elect
    guard (absent.attachments.toOption.any List.isEmpty &&
      (absentVerb.predicateContentFor (some `onlyFirst)).toOption.isNone)
    let older ← (registry.atEdition (fixture.key `governance) .enactedinitial).toOption
    guard (!validate s older.record.site s.record.tree.rows &&
      (older.attachments.toOption.any List.isEmpty))
  for (name,fieldName,kind) in [(`ordinary,`ordinary.action,none),(`entitlement,`entitlement.action,some NKind.right),
      (`forbidden,`forbidden.action,some .prohibition)] do
    let source ← (registry.atEdition (contrastFixture.key name) e).toOption
    let verb ← field source fieldName
    let frame ← (verb.predicateContentFor none).toOption
    guard (frame.modal.bind Cursor.modality == kind)
  return true
  ).getD false
#guard articleOrdinals.editions.all check
end CoordinatedContextReading

namespace NativeTargetSpecificObservation
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel AuthoringFixtureSupport
edition_family for registered "native-target-specific-observation" titled "Actual target and qualification" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S actions source 1 "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.target.authority"⟩ => { explanation := "Actual actor." }
    | VERB
      | VERB
        | VERB "improve" => model improve : ObjectId := ⟨"fixture.target.improve"⟩ => { explanation := "First action." }
        | NOUN .obj
          | ADJ .adjunction .amod
            | ADJ "public" => model qualifier : ObjectId := ⟨"fixture.target.public"⟩ => { explanation := "Common target qualification." }
            , { description := "Shared by both actual objects.", adjunctDistribution := .distributive }
          | NOUN
            | NOUN "records" => model records : ObjectId := ⟨"fixture.target.records"⟩ => { explanation := "First target." }
            | CCONJ "and"
            | NOUN "notices" .conj => model notices : ObjectId := ⟨"fixture.target.notices"⟩ => { explanation := "Second target." }
      | CCONJ "and"
      | VERB .conj
        | ADP .adjunction .obl
          | ADP "for" => model goalRole : ArgumentStructure.ThetaRole := .goal => { explanation := "Actual beneficiary, not direct object." }
          | NOUN "residents" .obl => model residents : ObjectId := ⟨"fixture.target.residents"⟩ => { explanation := "Actual benefactive target." }
        | VERB "serve" => model serve : ObjectId := ⟨"fixture.target.serve"⟩ => { explanation := "Second action." }
    | PUNCT "."

private def db : Option (Registry Edition) :=
  archive [fixture] editionFamily.reference? articleOrdinals.editions fun key _ =>
    if key == fixture.key `actions then some (1,"1","authorityimprovepublicrecordsandnoticesandforresidentsserve.") else none

private def statuses := [FactStatus.established,.negated,.undetermined]

private def check (e : Edition) : Bool := (show Option Bool from do
  let registry ← db
  let s ← (registry.atEdition (fixture.key `actions) e).toOption
  let improve ← field s `actions.improve
  let serve ← field s `actions.serve
  let officer ← field s `actions.authority
  let records ← field s `actions.records
  let notices ← field s `actions.notices
  let residents ← field s `actions.residents
  let qualifier ← field s `actions.qualifier
  let marker ← field s `actions.goalRole
  let actor ← officer.objectId.toOption
  let frame ← improve.predication.toOption
  let [first,second] ← (frame.participationDemands (0 : Nat)).toOption | none
  let [q1] ← first.participationQualificationDemands | none
  let [q2] ← second.participationQualificationDemands | none
  let .participation f := first.role | none
  let .participation g := second.role | none
  let .participationQualification edge1 := q1.role | none
  let .participationQualification edge2 := q2.role | none
  let goal ← (serve.predicateContentFor none).toOption
  let [recipient] ← (goal.thematicTargets .goal).toOption | none
  let (conduct,context) ← (recipient.observationDemands (0 : Nat)).toOption
  let .predicateObservation r := conduct.role | none
  guard (f.target.occurrence == records.id && g.target.occurrence == notices.id &&
    f.predicate.occurrence == improve.id && g.predicate == f.predicate &&
    f.subject.occurrence == officer.id && g.subject == f.subject &&
    edge1.edge.member.occurrence == qualifier.id && edge2.edge.member == edge1.edge.member &&
    edge1.edge.governor == records.id && edge2.edge.governor == notices.id &&
    q1 != q2 && r.target.occurrence == residents.id && r.predicate.occurrence == serve.id &&
    r.subject.any (·.occurrence == officer.id) && r.qualifications.isEmpty &&
    r.thematic.any (fun t => t.role == .goal && t.marker == marker.id) && context.isEmpty &&
    goal.object.isNone && (goal.thematicTargets .source).toOption.isNone)
  guard (statuses.all fun x => statuses.all fun y =>
    let facts := [(first,FactStatus.established),(second,.established),(q1,x),(q2,y),(conduct,.established)]
    first.read facts == .established && second.read facts == .established &&
    q1.read facts == x && q2.read facts == y &&
    (recipient.observationStatus 0 .established facts).toOption == some .established &&
    (first.qualifiedParticipationReport .established actor facts).any (fun a => a.applicability == .established && a.observed == x) &&
    (second.qualifiedParticipationReport .established actor facts).any (fun a => a.applicability == .established && a.observed == y) &&
    (first.qualifiedParticipationReport .established ⟨"wrong"⟩ facts).any
      (fun a => a.applicability == .negated && a.observed == x) &&
    (second.qualifiedParticipationReport .established ⟨"wrong"⟩ facts).any
      (fun a => a.applicability == .negated && a.observed == y) &&
    (recipient.actorObservationReport 0 .established actor facts).toOption.any
      (fun a => a.applicability == .established && a.observed == .established) &&
    (recipient.actorObservationReport 0 .established ⟨"wrong"⟩ facts).toOption.any
      (fun a => a.applicability == .negated && a.observed == .established))
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == residents.id then {row with grammar := {row.grammar with dependency := some .nmod}} else row
  let tree ← certify changed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let replacement (key : ProvisionId) (edition : Edition) : Except Failure (Record Label Bindings) :=
    if key == fixture.key `actions && edition == e then .ok ⟨s.record.site,tree⟩ else registry.record key edition
  let alt : Registry Edition := {registry with record := replacement}
  let other ← (alt.atEdition (fixture.key `actions) e).toOption
  let v ← field other `actions.serve
  return ((v.predicateContentFor none).toOption.bind (fun f => (f.thematicTargets .goal).toOption)).isNone
  ).getD false
#guard articleOrdinals.editions.all check
end NativeTargetSpecificObservation

namespace NativeOuterQuantifierScope
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel AuthoringFixtureSupport
edition_family for registered "native-outer-quantifier-scope" titled "Outer nominal quantifier scope" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S duty source 1 "1"
    | NOUN .nsubj
      | DET "all" .det => model universal : ScopeQuantifier := .universal => { explanation := "Quantifier over both actual classes." }
      | NOUN .any
        | NOUN condition officers
          | NOUN "officers" => model officers : ObjectId := ⟨"fixture.scope.officers"⟩ => { explanation := "First subject class." }
        | CCONJ "or"
        | NOUN .conj condition agents
          | NOUN "agents" => model agents : ObjectId := ⟨"fixture.scope.agents"⟩ => { explanation := "Second subject class." }
    | AUX "must" .aux => model modality : NKind := .duty => { explanation := "Shared duty." }
    | VERB "review" => model review : ObjectId := ⟨"fixture.scope.review"⟩ => { explanation := "Actual action." }
    | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.scope.records"⟩ => { explanation := "Independent object." }

private def db : Option (Registry Edition) :=
  archive [fixture] editionFamily.reference? articleOrdinals.editions fun key _ =>
    if key == fixture.key `duty then some (1,"1","allofficersoragentsmustreviewrecords") else none
private def check (e : Edition) : Bool := (show Option Bool from do
  let registry ← db
  let s ← (registry.atEdition (fixture.key `duty) e).toOption
  let root ← field s `duty
  let subject ← root.role .nsubj
  let target ← root.role .obj
  let marker ← field s `duty.universal
  let officers ← field s `duty.officers
  let agents ← field s `duty.agents
  let (outer,group) ← subject.universalGroupWithMarker
  guard (outer.id == marker.id && group.members.map (fun member => member.nominalHead.toOption.map (·.id)) ==
    [some officers.id,some agents.id] && group.members.all (·.id != outer.id) &&
    marker.binding.bind (·.meaning) == some (.quantifier .universal) &&
    target.universalGroupWithMarker.isNone)
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == marker.id then {row with grammar := {row.grammar with dependency := some .advmod}} else row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
  let replace (k : ProvisionId) (ed : Edition) : Except Failure (Record Label Bindings) :=
    if k == fixture.key `duty && ed == e then .ok ⟨s.record.site,tree⟩ else registry.record k ed
  let alt : Registry Edition := {registry with record := replace}
  let selected ← (alt.atEdition (fixture.key `duty) e).toOption
  let other ← field selected `duty
  return (other.role .nsubj).any (fun n => n.universalGroupWithMarker.isNone)
  ).getD false
#guard articleOrdinals.editions.all check
end NativeOuterQuantifierScope

namespace NativeQualifiedProvisionMembers
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "native-qualified-provision-members" titled "Qualified provision members" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S protection source 1 "1" retained_from .enactedinitial through .enactedinitial
      source 1 "1" retained_from .amendedlater
      ({ conclusion := "Protection of actual members.", scopeNote := "Each selected edition owns its qualification scope." })
    | NOUN "agency" .nsubj => model agency : ObjectId := ⟨"fixture.qualified.agency"⟩ => { explanation := "Actual party." }
    | VERB as frame model duty := NKind.duty
      | ADP .adjunction .obl
        | ADP "under" => model legalBasis : NormativeBasis := .sourceRequired => { explanation := "Actual basis." }
        | NOUN .obl
          | NOUN "statute" .nmod => model statute : ObjectId := ⟨"fixture.qualified.statute"⟩ => { explanation := "Actual instrument." }
          | NOUN "provision" => model provision : ObjectId := ⟨"fixture.qualified.provision"⟩ => { explanation := "Actual provision." }
        , { description := "Actual basis shared by each member.", adjunctDistribution := .distributive }
      | VERB "protect" => model protect : ObjectId := ⟨"fixture.qualified.protect"⟩ => { explanation := "Actual action." }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "citizen" => model citizen : ObjectId := ⟨"fixture.qualified.citizen"⟩ => { explanation := "Shared holder scope." }
          , { description := "Applies to each right.", adjunctDistribution := .distributive }
        | NOUN through .enactedinitial
          | NOUN .adjunction .nmod
            | NOUN
              | ADJ "private" .amod => model historicalPrivate : ObjectId := ⟨"fixture.qualified.private"⟩ => { explanation := "Nested qualification of asset, not claim." }
              | NOUN "asset" => model asset : ObjectId := ⟨"fixture.qualified.asset"⟩ => { explanation := "Actual nested owner." }
            | PART "of" .case
          | NOUN "claim" => model historicalClaim : ObjectId := ⟨"fixture.qualified.claim"⟩ => { explanation := "Old protected object." }
        | NOUN retained_from .amendedlater
          | NOUN
            | ADJ "private" .amod => model currentPrivate := protection.historicalPrivate => { explanation := "Revised first member only." }
            | NOUN "property" => model propertyRight : ObjectId := ⟨"fixture.qualified.property"⟩ => { explanation := "First object." }
          | CCONJ "and"
          | NOUN "claim" .conj => model currentClaim := protection.historicalClaim => { explanation := "Independent second object." }

formalized_article conditionalFixture retained_from .enactedinitial where
  | S conditional source 2 "1"
    | NOUN "agency" .nsubj => model agency := protection.agency => { explanation := "Actual subject." }
    | VERB as frame model rule := NKind.duty
      | VERB "protect" => model protect := protection.protect => { explanation := "Actual action." }
      | NOUN .obj condition claim
        | NOUN "claim" => model claim := protection.historicalClaim => { explanation := "Independent rule input." }

private def db : Option (Registry Edition) :=
  archive [fixture,conditionalFixture] editionFamily.reference? articleOrdinals.editions fun key e =>
    if key == fixture.key `protection then
      some (1,"1",if e == .enactedinitial then "agencyunderstatuteprovisionprotectcitizenprivateassetofclaim"
        else "agencyunderstatuteprovisionprotectcitizenprivatepropertyandclaim")
    else if key == conditionalFixture.key `conditional then some (2,"1","agencyprotectclaim")
    else none
private def statuses := [FactStatus.established,.negated,.undetermined]

private def check (e : Edition) : Bool := (show Option Bool from do
  let registry ← db
  let key := fixture.key `protection
  let s ← (registry.atEdition key e).toOption
  let main ← field s `protection.protect
  let agency ← field s `protection.agency
  let actor ← agency.objectId.toOption
  let frame ← main.predication.toOption
  let plan ← (frame.prepareQualifiedProvisionMembers (0 : Nat)).toOption
  let citizen ← field s `protection.citizen
  let citizenId ← citizen.objectId.toOption
  let basis ← field s `protection.provision
  let statute ← field s `protection.statute
  let privateNode ← field s (if e == .enactedinitial then `protection.historicalPrivate else `protection.currentPrivate)
  let privateId ← privateNode.objectId.toOption
  let claim ← field s (if e == .enactedinitial then `protection.historicalClaim else `protection.currentClaim)
  let claimId ← claim.objectId.toOption
  let propertyId : ObjectId := ⟨"fixture.qualified.property"⟩
  guard (plan.kind == .duty && plan.members.length == (if e == .enactedinitial then 1 else 2))
  for row in plan.members do
    let .participation value := row.participation.role | none
    let .adjunctObservation actual source := row.basis.role | none
    guard (source.meaning == .atomic (.legalBasis .sourceRequired) && source.nominal.occurrence == basis.id &&
      source.qualifications.any (fun edge => edge.member.occurrence == statute.id) &&
      actual.predicate.occurrence == main.id && actual.target.asReference == value.target &&
      value.nominalQualifications.any (fun edge => edge.member.occurrence == citizen.id) &&
      plan.accepts row.participation)
  let observe := fun citizenFact privateFact basisFact propertyFact claimFact => do
    let mut facts : Observations Nat := []
    for row in plan.members do
      let .participation value := row.participation.role | none
      let qualifiers ← row.participation.participationQualificationDemands
      facts := facts ++ [(row.basis,basisFact),(row.participation,
        if value.target.identity == .object propertyId then propertyFact else claimFact)]
      for q in qualifiers do
        let .participationQualification edge := q.role | none
        let status := if edge.edge.member.identity == .object citizenId then citizenFact
          else if edge.edge.member.identity == .object privateId then privateFact
          else if edge.edge.member.identity == .object ⟨"fixture.qualified.asset"⟩ then .established
          else .negated
        facts := facts ++[(q,status)]
    return facts
  guard (statuses.all fun force => statuses.all fun c => statuses.all fun p =>
    statuses.all fun b => statuses.all fun property => statuses.all fun claim =>
      (observe c p b property claim).any fun facts =>
        (plan.reports force actor facts).any fun rows =>
          let common := force.and (c.and b)
          rows.map (fun (member,r) => (member,r.applicability.and r.observed)) ==
            (if e == .enactedinitial then [(claimId,common.and (p.and claim))]
             else [(propertyId,common.and (p.and property)),(claimId,common.and claim)]))
  -- Re-preparation is the same source selection, not a second model.
  for p in statuses do
    let facts ← observe .established p .established .established .undetermined
    let fresh ← (frame.prepareQualifiedProvisionMembers (0 : Nat)).toOption
    let old ← plan.reports .established actor facts
    let current ← fresh.reports .established actor facts
    guard (fresh.members.map (·.participation) == plan.members.map (·.participation) &&
      fresh.members.map (·.basis) == plan.members.map (·.basis) &&
      current.map (fun (m,r) => (m,r.applicability,r.observed)) ==
        old.map (fun (m,r) => (m,r.applicability,r.observed)))
  let .error .missingEvidence := select registry key .incompleteEvidence | none
  let oldOrNew ← (observe .established .negated .established .established .established)
  guard ((plan.reports .established ⟨"fixture.unrelated"⟩ oldOrNew).any
    (fun rows => rows.all (fun (_,r) => r.applicability == .negated)))
  let uncertain ← observe .established .negated .undetermined .established .established
  guard ((plan.reports .established actor uncertain).any (fun rows =>
    rows.map (fun (_,r) => r.applicability.and r.observed) ==
      (if e == .enactedinitial then [.negated] else [.negated,.undetermined])))
  let conditional ← (registry.atEdition (conditionalFixture.key `conditional) e).toOption
  let cv ← field conditional `conditional.protect
  let cf ← cv.predication.toOption
  guard ((cf.prepareQualifiedProvisionMembers (0 : Nat)).toOption.isNone)
  let root ← field s `protection
  let wrapper ← field s `protection.frame
  guard (root.node.start ≤ wrapper.id && wrapper.id ≤ root.id &&
    wrapper.node.start ≤ main.id && main.id ≤ wrapper.id &&
    (query s `missingField).toOption.isNone)
  let otherEdition := if e == .enactedinitial then Edition.amendedlater else Edition.enactedinitial
  let other ← (registry.atEdition key otherEdition).toOption
  let otherMain ← field other `protection.protect
  let otherFrame ← otherMain.predication.toOption
  let otherPlan ← (otherFrame.prepareQualifiedProvisionMembers (0 : Nat)).toOption
  guard (s.record.site != other.record.site && s.record.site.source.provision.edition !=
    other.record.site.source.provision.edition &&
    otherPlan.members.all (fun member => !plan.accepts member.participation) &&
    !validate s other.record.site other.record.tree.rows &&
    !validate other s.record.site s.record.tree.rows)
  if e == .enactedinitial then
    let [member] := plan.members | none
    let .participation evidence := member.participation.role | none
    let asset ← field s `protection.asset
    let some nested := evidence.nominalQualifications.find? (fun edge => edge.member.occurrence == asset.id) | none
    let some leaf := evidence.nominalQualifications.find? (fun edge => edge.member.occurrence == privateNode.id) | none
    guard (nested.governor == claim.id && leaf.governor == asset.id)
    let original := evidence.nominalQualifications
    let wrongPath := {nested with attachment := claim.id}
    let wrongOwner := {nested with member := {nested.member with occurrence := claim.id}}
    let cycle := {nested with member := evidence.target}
    let alternatives := [original.reverse,
      original.map (fun v => if v == nested then wrongPath else v),
      original.map (fun v => if v == nested then wrongOwner else v),
      original ++ [nested], original ++ [cycle]]
    guard (alternatives.all (fun edges =>
      !plan.accepts {member.participation with role := .participation {evidence with nominalQualifications := edges}}))
    let otherClaim ← otherPlan.members.find? (fun member =>
      match member.participation.role with | .participation p => p.target.identity == .object claimId | _ => false)
    let .participation newEvidence := otherClaim.participation.role | none
    let forged := {newEvidence with nominalQualifications := newEvidence.nominalQualifications ++ [nested]}
    let forgedKey := {otherClaim.participation with role := .participation forged}
    guard (!otherPlan.accepts forgedKey)
  let modality ← field s `protection.duty
  let rows := s.record.tree.rows
  let replaceRows (changed : Program Label Bindings) : Option Bool := do
    let tree ← certify changed
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
    let replace (k : ProvisionId) (ed : Edition) : Except Failure (Record Label Bindings) :=
      if k == key && ed == e then .ok ⟨s.record.site,tree⟩ else registry.record k ed
    let alt : Registry Edition := {registry with record := replace}
    let selected ← (alt.atEdition key e).toOption
    let v ← field selected `protection.protect
    return ((v.predication).toOption.bind (fun f => (f.prepareQualifiedProvisionMembers (0 : Nat)).toOption)).isNone
  let moved := rows.zipIdx.map fun (row,i) =>
    if i == privateNode.id then {row with grammar := {row.grammar with dependency := some .obj}} else row
  guard ((replaceRows moved).getD false)
  for conflict in [false,true] do
    let altered := rows.zipIdx.map fun (row,i) =>
      if i == modality.id then
        let values := row.value.getD []
        {row with value := some (if conflict then values ++
          [{declaration := none,identity := none,referent := none,meaning := some (.modality .prohibition)}]
          else values.filter (fun b => b.meaning != some (.modality .duty)))}
      else row
    guard ((replaceRows altered).getD false)
  -- The static cursor has no independently writable token anchor. Removing
  -- its actual field identity invalidates the checked source instead.
  let unbound := rows.zipIdx.map fun (row,i) =>
    if i == privateNode.id then {row with names := []} else row
  let unboundTree ← certify unbound
  let noName ← selectedEdit s (fun i row => if i == privateNode.id then {row with names := []} else row)
  let unnamed ← (noName.atEdition key e).toOption
  let privateName := if e == .enactedinitial then `protection.historicalPrivate else `protection.currentPrivate
  return unboundTree.index.text == s.record.tree.index.text && !validate s s.record.site unbound &&
    (query unnamed privateName).toOption.isNone
  ).getD false
#guard articleOrdinals.editions.all check
end NativeQualifiedProvisionMembers

namespace ExplicitCategoryReference
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects
private def k : ObjectId := ⟨"fixture.kind"⟩
private def other : ObjectId := ⟨"fixture.other"⟩
private def system : ObjectId := ⟨"fixture.system"⟩
private def otherSystem : ObjectId := ⟨"fixture.other-system"⟩
private def identityOnly : SourcePayloadBinding := ⟨none,some k,none,none⟩
private def concrete : SourcePayloadBinding := ⟨none,none,some (.object k),none⟩
private def category : SourcePayloadBinding := ⟨none,none,some (.category system k),none⟩
private def wrongKind : SourcePayloadBinding := ⟨none,none,some (.category system other),none⟩
private def wrongSystem : SourcePayloadBinding := ⟨none,none,some (.category otherSystem k),none⟩
private def typedNorm : SourcePayloadBinding := ⟨none,some k,none,some (.modality .right)⟩
-- The local category is explicit, not computed from the source key.
#guard (reconcileReferencePayload identityOnly category).toOption == some category
#guard (reconcileReferencePayload identityOnly identityOnly).toOption == some identityOnly
#guard (reconcileReferencePayload identityOnly wrongKind).toOption.isNone
-- An explicit concrete referent must never acquire a category from a citation.
#guard (reconcileReferencePayload concrete category).toOption.isNone
#guard (reconcileReferencePayload typedNorm category).toOption.isNone
-- A previously typed category keeps its entire reference, including system.
#guard (reconcileReferencePayload category category).toOption == some category
#guard (reconcileReferencePayload category wrongSystem).toOption.isNone
#guard (reconcileReferencePayload category concrete).toOption.isNone
-- A plain key carries no system claim. Only the local typed source asserts
-- it; another explicitly authored system is distinct, never silently merged.
#guard (reconcileReferencePayload identityOnly wrongSystem).toOption == some wrongSystem
#guard wrongSystem.referent != category.referent
end ExplicitCategoryReference

namespace ReferenceAwarePassiveParticipation
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization AuthoringFixtureSupport
edition_family for registered "reference-aware-passive" titled "Reference-aware passive evidence" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S protection source 1 "1"
    | NOUN .nsubj model themeRole : ArgumentStructure.ThetaRole := .theme
      | NOUN "licensees" => model holder : ObjectRef := (.category ⟨"fixture.holderSystem"⟩ ⟨"fixture.licensee"⟩)
    | VERB
      | AUX "not" .aux => model prohibition : NKind := .prohibition
      | VERB "suffer" => model affected : ObjectId := ⟨"fixture.suffer"⟩
      | NOUN .obj
        | NOUN .adjunction .nmod model agentRole : ArgumentStructure.ThetaRole := .agent
          | NOUN
            | NOUN "councils" => model councils : ObjectRef := (.category ⟨"fixture.actorSystem"⟩ ⟨"fixture.council"⟩)
            | CCONJ "or"
            | NOUN .conj
              | ADJ "local" .amod => model locality : ObjectId := ⟨"fixture.local"⟩
              | NOUN "groups" => model groups : ObjectRef := (.category ⟨"fixture.actorSystem"⟩ ⟨"fixture.group"⟩)
            | CCONJ "or"
            | NOUN "someone" .conj => model person : ObjectRef := (.object ⟨"fixture.person"⟩)
          | PART "'s" .case
        | NOUN "interference" => model interference : ObjectId := ⟨"fixture.interference"⟩

private def check : Option Bool := do
  let key := fixture.key `protection
  let db ← archive [fixture] editionFamily.reference? articleOrdinals.editions
    (fun k _ => if k == key then some (1,"1","licenseesnotsuffercouncilsorlocalgroupsorsomeone'sinterference") else none)
  let holderRef := ObjectRef.category (oid "holderSystem") (oid "licensee")
  let expected : List ObjectRef := [.category (oid "actorSystem") (oid "council"),
    .category (oid "actorSystem") (oid "group"),.object (oid "person")]
  let mut byEdition := []
  for e in articleOrdinals.editions do
    let s ← (db.atEdition key e).toOption
    let holder ← field s `protection.holder
    let agent ← field s `protection.agentRole
    let action ← field s `protection.interference
    let locality ← field s `protection.locality
    let nodes ← [`protection.councils,`protection.groups,`protection.person].mapM (field s)
    let [_,localNode,_] := nodes | none
    let verb ← field s `protection.affected
    let frame ← verb.predication.toOption
    let keys ← (frame.participationDemands (1 : Nat)).toOption
    guard (keys.length == expected.length && keys.eraseDups.length == expected.length)
    for ((fact,node),ref) in (keys.zip nodes).zip expected do
      let .participation actual := fact.role | none
      guard (fact.site == s.record.site && actual.subject == ⟨holder.id,holderRef⟩ &&
        actual.target == actual.subject && actual.targetObject.isNone &&
        actual.participant == ⟨node.id,ref⟩ && actual.role == .thematic .agent &&
        actual.nominalAction == some ⟨action.id,oid "interference"⟩)
      let [direct] := actual.nominalQualifications.filter (·.governor == action.id) | none
      guard (direct.attachment == agent.id && direct.member == actual.participant && direct.relation == .nmod &&
        actual.nominalQualifications.length == (if node.id == localNode.id then 2 else 1) &&
        (actual.nominalQualifications.any (fun q => q.governor == node.id && q.member.occurrence == locality.id)) ==
          (node.id == localNode.id))
      let qualifications ← fact.participationQualificationDemands
      guard (qualifications.length == actual.nominalQualifications.length &&
        fact.read [(fact,.established)] == .established && fact.read [] == .undetermined &&
        fact.read ((keys.filter (· != fact)).map (fun k => (k,.established))) == .undetermined)
      if let .category system kind := ref then
        let wrongSystem := {fact with role := .participation {actual with participant :=
          {actual.participant with identity := .category (oid "wrongSystem") kind}}}
        let wrongKind := {fact with role := .participation {actual with participant :=
          {actual.participant with identity := .category system (oid "wrongKind")}}}
        let wrongConcrete := {fact with role := .participation {actual with participant :=
          {actual.participant with identity := .object kind}}}
        guard ([wrongSystem,wrongKind,wrongConcrete].all (fun other => fact.read [(other,.established)] == .undetermined))
    byEdition := byEdition ++ [keys]
  let [old,current] := byEdition | none
  return old.length == current.length && current.all (fun k =>
    k.read (old.map (fun previous => (previous,.established))) == .undetermined)
#guard check == some true
end ReferenceAwarePassiveParticipation
