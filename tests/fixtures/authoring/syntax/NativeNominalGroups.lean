import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeNominalGroup
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "native-nominal-group" titled "Native nominal group" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article groupFixture retained_from .enactedinitial where
  | S qualified source 1 "1"
    | NOUN as frames : (List SourceNominalFrame)
      | NOUN .adjunction .nmod
        | NOUN "owner" => model owner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
        | PART "of", { explanation := "Possessor.", value := .fromSyntax }
        , { description := "Owner of both.", adjunctDistribution := .distributive }
      | ADJ .adjunction .amod
        | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Qualification." }
        , { description := "Each is qualified.", adjunctDistribution := .distributive }
      | NOUN
        | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First." }
        | CCONJ "and"
        | NOUN "interests" .conj => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "Second." }
#guard qualified.frames.map (·.head) == [qualified.rights, qualified.interests]
#guard qualified.frames.all (fun frame => (frame.modifierAt? .nmod).map (·.value) == some qualified.owner && (frame.modifierAt? .amod).map (·.value) == some qualified.lawful)
#guard qualified.frames.all (fun frame => frame.directQualifications.all (fun edge => edge.governed.source == frame.headBinding.source))
#guard qualified.frames.map (fun frame => frame.headBinding.source.toList) == [[0,2,0],[0,2,2]]
#guard qualified.frames.all (fun frame => (frame.modifierAt? .nmod).map (·.source.toList) == some [0,0,0] && (frame.modifierAt? .amod).map (·.source.toList) == some [0,1,0])
#guard (qualified.syntax.nominalFrameFor? ``qualified.frames).isNone
#guard
  let tree : ClauseTree ReviewTypeBinding := qualified.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .nmod then node.withDependency .obj else node
  tree.components.map (·.text) == qualified.syntax.components.map (·.text) &&
    (tree.nominalProjectFor? (Value := List SourceNominalFrame) ``qualified.frames).isNone
end NativeNominalGroup

namespace NativeNominalVersionGeometry
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "nominal-version-geometry" titled "Nominal version geometry" where
  enacted ("initial", 20260101)
  amended ("second", 20270101)
  amended ("third", 20280101)
formalized_article fixture retained_from .enactedinitial where
  | S versioned source 1 "1"
      ({ conclusion := "Protection", scopeNote := "Actual categories", value := some frames })
    | NOUN "state" .nsubj => model actor : ObjectId := ⟨"fixture.state"⟩ => { explanation := "Actual actor." }
    | VERB "protect" => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Actual action." }
    | NOUN .obj as frames : (List SourceNominalFrame)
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
            | PART "other", { explanation := "Open category.", value := .fromSyntax }
            | NOUN as third
              | ADJ "non-public" .amod => model thirdKind : ObjectId := ⟨"fixture.nonpublic"⟩ => { explanation := "Independent category." }
              | NOUN "economy" => model thirdHead : ObjectId := ⟨"fixture.thirdHead"⟩ => { explanation := "Category head." }
        | PART "of", { explanation := "Ownership.", value := .fromSyntax }
        , { description := "Classes apply to both.", adjunctDistribution := .distributive }
      | ADJ .adjunction .amod
        | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Actual qualification." }
        , { description := "Each object must be lawful.", adjunctDistribution := .distributive }
      | NOUN
        | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First object." }
        | CCONJ "and"
        | NOUN "interests" .conj => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "Second object." }
private def categories (edition : Edition) : List ObjectId :=
  [versioned.firstHead] ++ (if edition == .enactedinitial then [] else [versioned.secondHead]) ++
    (if edition == .amendedthird then [versioned.thirdHead] else [])
#guard [Edition.enactedinitial, .amendedsecond, .amendedthird].all fun edition =>
  (versioned.modelAt edition).any fun model =>
    model.expected.map (·.head) == [versioned.rights, versioned.interests] &&
    model.expected.all (fun frame => (frame.directQualifications.filter (·.role == .nmod)).map (·.modifier.value) == categories edition &&
      (frame.modifierAt? .amod).map (·.value) == some versioned.lawful &&
      frame.directQualifications.all (fun edge => edge.governed.source == frame.headBinding.source))
#guard [Edition.enactedinitial, .amendedsecond, .amendedthird].all fun edition =>
  (versioned.retainedSyntax edition).join.any fun original =>
    let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
      let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
      if label.cat.dependency == some .amod && label.cat.fields.isEmpty && !children.isEmpty then node.withDependency .obj else node
    changed.components.map (·.text) == original.components.map (·.text) &&
    (versioned.retainedSource.evaluate edition changed).isNone
#guard (versioned.retainedSyntax .amendedthird).join.any fun tree =>
  (versioned.retainedSource.evaluate .enactedinitial tree).isNone
end NativeNominalVersionGeometry
namespace NativeDirectNominalGroup
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "native-direct-nominal-group" titled "Direct qualified nominal group" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S fixed source 1 "1"
    | NOUN as frames : (List SourceNominalFrame)
      | NOUN
        | NOUN .adjunction .compound
          | NOUN "trade" => model trade : ObjectId := ⟨"fixture.trade"⟩ => { explanation := "First field." }
          | NOUN "industry" .conj => model industry : ObjectId := ⟨"fixture.industry"⟩ => { explanation := "Second field." }
        | NOUN "service" => model service : ObjectId := ⟨"fixture.service"⟩ => { explanation := "Head." }
      | CCONJ "and"
      | NOUN .conj
        | ADJ "public" .amod => model publicKind : ObjectId := ⟨"fixture.public"⟩ => { explanation := "Quality." }
        | NOUN "center" => model center : ObjectId := ⟨"fixture.center"⟩ => { explanation := "Head." }
#guard fixed.frames.map (·.head) == [fixed.service, fixed.center] &&
  fixed.frames.map (·.qualifiers) == [[fixed.trade, fixed.industry], [fixed.publicKind]]
#guard
  let original := fixed.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .amod then node.withDependency .obj else node
  (changed.nominalProjectFor? (Value := List SourceNominalFrame) ``fixed.frames).isNone
end NativeDirectNominalGroup

namespace NativePredicateMemberObservations
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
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
private def evidence (action target facet : ObjectId) : FactStatus :=
  if action == exampleFrame.protect && target == exampleFrame.assets && facet == exampleFrame.publicKind then .undetermined
  else .established
private def observe : PredicateMemberCase := ⟨exampleFrame.agency, .dependency .obj,
  fun frame member => Observation.predicateMemberQualifications frame member evidence, none⟩
#guard (exampleFrame.actions.query.evaluate observe).toOption.any fun result =>
  result.map (fun (frame, members) => (frame.predicate, members.map fun row => (row.member.value,row.status))) ==
    [(some exampleFrame.protect, [(some exampleFrame.assets,.undetermined),(some exampleFrame.records,.established)]),
      (some exampleFrame.publish,[(some exampleFrame.notice,.established)])]
#guard (exampleFrame.actions.query.evaluate {observe with party := ⟨"fixture.wrong"⟩}).toOption == some []
#guard exampleFrame.actions[0]?.any fun frame =>
  (frame.argumentAt? .obj).any fun arg => arg.nominalFrames.isEmpty &&
    arg.nominalStructure.all (fun member => member.resolution == .relative && member.lexicalFrame?.isSome)
#guard
  let original := exampleFrame.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``exampleFrame.publicKind then node.withDependency .obj else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    ({exampleFrame.actions.query with originCertificate := none, tree := changed}.evaluate observe).toOption.isNone &&
    (match changed.predicateFramesFor? ``exampleFrame.actions with
     | none => true
     | some frames => frames.any fun frame =>
       (frame.argumentAt? .obj).any fun arg =>
         arg.nominalStructure.any fun nominal =>
           (nominal.headBinding.bind (·.value)) == some exampleFrame.assets &&
           nominal.resolution == .unresolved && nominal.lexicalFrame?.isNone)
end NativePredicateMemberObservations

namespace ControlledPredicateGroup
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "controlled-predicate-group" titled "Controlled nonfinite subject" where
  enacted ("initial", 20260101)
formalized_article controlled retained_from .enactedinitial where
  | S measures source 1 "1"
    | NOUN "Agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Overt controller." }
    | ADP .adjunction .advcl
      | ADP "by", { explanation := "Means marker.", value := .fromSyntax }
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

#guard measures.actions.length == 2 &&
  measures.actions.all (fun frame => frame.subjectBinding?.bind (·.value) == some measures.agency)

private def assess : PredicateMemberCase :=
  ⟨measures.agency, .dependency .obj,
    fun frame _ => if frame.predicate == some measures.collect then .established else .undetermined,
    some .established⟩
#guard (measures.actions.query.evaluate assess).toOption.any fun rows =>
  rows.map (fun (frame, members) => (frame.predicate, members.map (·.status))) ==
    [(some measures.collect, [.established]), (some measures.publish, [.undetermined])]
#guard (measures.actions.query.evaluate ({ assess with party := ⟨"fixture.other"⟩ } : PredicateMemberCase)).toOption.any fun (rows : List (SourcePredicateFrame × List NormativeMemberReport)) =>
  rows.length == 2 && rows.all (fun (_, members) => members.all (·.status == .negated))
#guard (measures.actions.query.evaluate ({ assess with scope := some .negated } : PredicateMemberCase)).toOption.any fun (rows : List (SourcePredicateFrame × List NormativeMemberReport)) =>
  rows.length == 2 && rows.all (fun (_, members) => members.all (·.status == .negated))

private def changeControl (tree : ClauseTree ReviewTypeBinding) (changeRole : Bool) :
    ClauseTree ReviewTypeBinding := tree.fold fun label children =>
  let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
  if label.cat.fields.contains ``measures.actions then
    if changeRole then node.withDependency .obj
    else
      match label with
      | .phrase category kind =>
        let note := category.note.map (fun review => { review with controlledSubject := false })
        RoseTree.node (.phrase { category with note := note } kind) children
      | _ => node
  else node

#guard [false, true].all fun role =>
  let original := measures.syntax
  let changed := changeControl original role
  original.components.map (·.text) == changed.components.map (·.text) &&
  ({ measures.actions.query with originCertificate := none, tree := changed }.evaluate assess).toOption.isNone &&
  (changed.predicateFramesFor? ``measures.actions).all (·.all (·.subjectBinding?.isNone))
end ControlledPredicateGroup

namespace DirectSupportedPredicateGroup
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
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

#guard distinctBranches.actions.map (·.predicate) == [some distinctBranches.inspect, some distinctBranches.regulate]
#guard distinctBranches.actions.all fun frame =>
  frame.subjectBinding?.bind (·.value) == some distinctBranches.agency &&
  (frame.membersFor? (.thematic .theme)).map (·.map (·.value)) == some [some distinctBranches.entities] &&
  (frame.membersAt? .obj).isNone

#guard
  let original := distinctBranches.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .cc && label.terminal?.any (fun (_, word) => word.text == "and")
    then node.withDependency .obj else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (changed.predicateFramesFor? ``distinctBranches.actions).isNone

#guard administer.actions.map (·.predicate) == [some administer.inspect, some administer.regulate]
#guard administer.actions.all fun frame =>
  frame.subjectBinding?.bind (·.value) == some administer.agency &&
  (frame.membersFor? (.thematic .theme)).map (·.map (·.value)) == some [some administer.entities] &&
  frame.legalBasisBinding?.map (·.value) == some administer.law &&
  (frame.membersAt? .obl).isNone
#guard (administer.actions.query.evaluate
  (⟨administer.agency, .thematic .theme,
    fun frame _ => if frame.legalBasisBinding?.map (·.value) == some administer.law then .established else .undetermined,
    some .established⟩ : PredicateMemberCase)).toOption.any fun rows =>
      rows.length == 2 && rows.all (fun (_, members) => members.map (·.status) == [.established])

#guard
  let original := administer.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.terminal?.any (fun (_, word) => word.text == "perform") then node.withDependency .obj else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (changed.predicateFramesFor? ``administer.actions).isNone
end DirectSupportedPredicateGroup

namespace PredicateParticipation
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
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

private def assess : PredicateParticipationCase :=
  ⟨.dependency .obj,
    fun _ target => if target.value == some providers.parks then .negated else .established,
    fun frame subject target =>
      if subject.value == some providers.agency && frame.predicate == some providers.maintain &&
          target.value == some providers.parks then .established
      else if subject.value == some providers.community && frame.predicate == some providers.repair &&
          target.value == some providers.roads then .negated
      else .undetermined⟩

#guard providers.actions.length == 2 && providers.actions.all fun frame =>
  frame.subjectBinding?.isNone &&
  (frame.subjectBindings?.bind (List.mapM (·.value))) == some [providers.agency, providers.community]
#guard (providers.actions.query.evaluate assess).toOption.any fun rows =>
  rows.map (fun (frame, members) =>
    (frame.predicate, members.map (fun member =>
      (member.member.value, member.applicability, member.participants.map (fun report =>
        (report.member.value, report.status)))))) ==
    [(some providers.maintain, [(some providers.parks, .negated,
      [(some providers.agency, .established), (some providers.community, .undetermined)])]),
     (some providers.repair, [(some providers.roads, .established,
      [(some providers.agency, .undetermined), (some providers.community, .negated)])])]

-- A party-selecting query cannot assert one of several subjects is the
-- sole statutory provider merely because it occurs in the text.
#guard (providers.actions.query.evaluate
  (⟨providers.agency, .dependency .obj, fun _ _ => .established, some .established⟩ :
    PredicateMemberCase)).toOption.isNone

#guard
  let original := providers.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .nsubj then node.withDependency .obj else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (({ providers.actions.query with originCertificate := none, tree := changed }).evaluate assess).toOption.isNone

-- Existing one-subject frames go through the same selection.
#guard DirectSupportedPredicateGroup.administer.actions.all fun frame =>
  (frame.subjectBindings?.bind (List.mapM (·.value))) ==
    some [DirectSupportedPredicateGroup.administer.agency] &&
  frame.subjectBinding?.bind (·.value) == some DirectSupportedPredicateGroup.administer.agency
end PredicateParticipation

namespace PredicativeQualification
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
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

private def observe : PredicateQualificationCase :=
  ⟨fun _ q => if q.predicate.predicate == some services.rest then .negated else .established,
   fun _ subject q =>
     if q.target.value != some services.facilities || q.predicate.subjectBinding?.bind (·.value) != some services.workers
       then .undetermined
     else if subject.value == some services.agency && q.predicate.predicate == some services.rest then .established
     else if subject.value == some services.community && q.predicate.predicate == some services.recover then .negated
     else .undetermined⟩

#guard (services.development.query.evaluate observe).toOption.any fun rows =>
  rows.flatMap (fun row => row.2.map fun q => (q.qualification.predicate.predicate,q.applicability,
    q.participants.map (fun p => (p.member.value,p.status)))) ==
    [(some services.rest,.negated,[(some services.agency,.established),(some services.community,.undetermined)]),
     (some services.recover,.established,[(some services.agency,.undetermined),(some services.community,.negated)])]
#guard (services.development.query.evaluate observe).toOption.any fun rows =>
  let qualifications := rows.flatMap (·.2)
  (qualifications.map (·.qualification.target.source)).eraseDups.length == 1 &&
  (qualifications.map (·.qualification.predicate.headSource)).eraseDups.length == 2

#guard
  let original := services.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .acl then node.withDependency .obj else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (({ services.development.query with originCertificate := none, tree := changed }).evaluate observe).toOption.isNone

-- A competing query value must not be accepted merely because it contains
-- the same lexical source text and actual outer subject.
#guard
  let source := services.development.query
  let corrupt := { source.value with arguments := [] }
  (({ source with value := corrupt }).evaluate observe).toOption.isNone
end PredicativeQualification

namespace ConditionalClausalPredicates
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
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

private def evidence (a r premise actual : FactStatus) : ConditionalClausalCase :=
  ⟨.established,
    fun f => if f.subjectBinding?.bind (·.value) == some benefits.agency then .established else .undetermined,
    fun f => match f.subjectBindings? with
      | some subjects => FactStatus.all (subjects.map fun subject =>
          if subject.value == some benefits.applicants then a
          else if subject.value == some benefits.residents then r else .undetermined)
      | none => .undetermined,
    fun _ fs => match fs with
      | [f] => if f.predicate == some benefits.showProof && f.membersAt? .obj == some [benefits.certificate] then premise else .undetermined
      | _ => .undetermined,
    fun f => if f.predicate == some benefits.receive && f.membersAt? .obj == some [benefits.aid] then actual else .undetermined⟩

#guard [FactStatus.established,.negated,.undetermined].all fun a =>
  [FactStatus.established,.negated,.undetermined].all fun r =>
  [FactStatus.established,.negated,.undetermined].all fun p =>
  [FactStatus.established,.negated,.undetermined].all fun v =>
    (benefits.requirement.query.evaluate (evidence a r p v)).toOption.any fun reports =>
      reports.map (fun report => (report.applicability,report.observation)) == [((a.and r).and p,v)]

-- Same text, wrong attachment of the condition's actual evidence object:
-- the premise is no longer established, even if case evidence is affirmative.
#guard
  let original := benefits.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``benefits.certificate then node.withDependency .advmod else node
  let reports : Except ConditionError (List ConditionalClausalReport) :=
    ({ benefits.requirement.query with originCertificate := none, tree := changed }).evaluate
      (evidence .established .established .established .established)
  original.components.map (·.text) == changed.components.map (·.text) &&
    reports.toOption.any (fun rows => rows.map ConditionalClausalReport.applicability == [FactStatus.undetermined])
end ConditionalClausalPredicates

namespace NativeAdpositionalNominalGeometry
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "native-adpositional-nominal" titled "Native adpositional nominal geometry" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S directed source 1 "1"
    | NOUN as frames : (List SourceNominalFrame)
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

#guard directed.frames.map (·.head) == [directed.discriminate,directed.coerce]
#guard directed.frames.map (fun frame => frame.directQualifications.filterMap fun q =>
  if q.role == .nmod then some q.modifier.value else none) ==
    [[directed.group],[directed.office,directed.group]]
#guard directed.frames.all (fun frame => frame.directQualifications.any fun edge =>
  edge.modifier.value == directed.group && edge.modifier.source.toList == [0,0,1,1] &&
  frame.quantifierAt? edge.modifier.source == some .universal)
#guard
  let original := directed.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .obl then node.withDependency .obj else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (changed.nominalFramesFor? ``directed.frames).isNone
#guard
  let original := directed.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    if label.cat.linguistic == some (.lex .ADP) && !children.isEmpty then
      match children.find? (fun child => child.value.cat.dependency == some .obl) with
      | some child => RoseTree.node label (children ++ [child.withDependency .iobj])
      | none => RoseTree.node label children
    else RoseTree.node label children
  (changed.nominalFramesFor? ``directed.frames).isNone
#guard
  let original := directed.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let updated := if label.cat.linguistic == some (.lex .ADP) && !children.isEmpty then
      match label with
      | .phrase cat kind => .phrase {cat with note := cat.note.map (fun note =>
        {note with adjunctDistribution := .collective})} kind
      | _ => label
      else label
    RoseTree.node updated children
  original.components.map (·.text) == changed.components.map (·.text) &&
    (changed.nominalFramesFor? ``directed.frames).isNone
end NativeAdpositionalNominalGeometry

namespace NativeSharedConditionGeometry
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "shared-condition-geometry" titled "Shared condition geometry" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S directing source 1 "1"
    | VERB
      | VERB "prohibit" => model prohibition : NKind := .prohibition => { explanation := "Legal effect." }
      | NOUN .obj model rule := directing.prohibition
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
          | VERB .any model rule := relative.prohibition
            | VERB condition disturb
              | VERB "disturb" => model disturb : ObjectId := ⟨"fixture.disturb"⟩ => { explanation := "First conduct." }
              | NOUN "order" .obj => model order : ObjectId := ⟨"fixture.order"⟩ => { explanation := "First object." }
            | CCONJ "or"
            | VERB .conj condition harm
              | VERB "harm" => model harm : ObjectId := ⟨"fixture.harm"⟩ => { explanation := "Second conduct." }
              | NOUN "health" .obj => model health : ObjectId := ⟨"fixture.health"⟩ => { explanation := "Second object." }
          | PART "that", { explanation := "Restrictive attachment." }
        | NOUN "conduct" => model conduct : ObjectId := ⟨"fixture.conduct"⟩ => { explanation := "Actual common nominal head." }

#guard (directing.syntax.conditionSource? `audience).any fun condition =>
  condition.role == .nmod && condition.binding.value == directing.audience &&
  condition.governed.map (·.value) == [directing.abuse,directing.coercion] &&
  (condition.governed.map (·.source)).eraseDups.length == 2
#guard
  let facts : SourceConditionEvidence := ⟨fun condition =>
    if condition.binding.value == directing.audience &&
       condition.governed.map (·.value) == [directing.abuse,directing.coercion] then .established
    else if condition.binding.value == directing.abuse then .established else .negated⟩
  (directing.rule.query.evaluate (RuleCase.mk .established facts)).toOption.any (·.status == .established)
#guard
  [(`disturb,relative.disturb,relative.order),(`harm,relative.harm,relative.health)].all fun (key, action, object) =>
    (relative.syntax.conditionSource? key).any fun condition =>
      condition.role == .acl && condition.binding.value == action &&
      condition.governed.map (·.value) == [relative.conduct] &&
      match condition.content with
      | .predicate f => f.predicate == some action && f.membersAt? .obj == some [object]
      | _ => false
#guard
  let facts : SourceConditionEvidence := ⟨fun condition =>
    match condition.content with
    | .predicate f => FactStatus.ofBool (f.predicate == some relative.harm && f.membersAt? .obj == some [relative.health])
    | _ => .undetermined⟩
  (relative.rule.query.evaluate (RuleCase.mk .established facts)).toOption.any (·.status == .established)
#guard
  let q := relative.rule.query
  let changed : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``relative.health then node.withDependency .iobj else node
  let facts : SourceConditionEvidence := ⟨fun condition =>
    match condition.content with
    | .predicate f => FactStatus.ofBool (f.predicate == some relative.harm && f.membersAt? .obj == some [relative.health])
    | _ => .undetermined⟩
  let result : Except ConditionError (ConditionalConclusion NKind) :=
    ({q with originCertificate := none, tree := changed}).evaluate (RuleCase.mk .established facts)
  q.tree.components.map (·.text) == changed.components.map (·.text) &&
    result.toOption.all (fun answer => answer.status != FactStatus.established)
end NativeSharedConditionGeometry

namespace NativeInstrumentalObservation
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "native-instrumental-observation" titled "Native instrumental observation" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S exercise source 1 "1"
      ({ conclusion := "Joint actions.", scopeNote := "Actual instrumental and noninstrumental contexts.", value := some protect })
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
      ({ conclusion := "Different actor.", scopeNote := "Independent actor not inherited.", value := some protect })
    | NOUN "agencies" .nsubj => model actor := exercise.agencies => { explanation := "Actual governing actor." }
    | ADP .adjunction .advcl
      | ADP "through" => model channel : ArgumentStructure.ThetaRole := .instrument => { explanation := "Instrumental." }
      | VERB .xcomp
        | NOUN "councils" .nsubj => model actor2 := exercise.councils => { explanation := "Different actor." }
        | VERB "reviewing" => model review := exercise.review => { explanation := "Explicit method." }
        | NOUN "files" .obj => model files := exercise.files => { explanation := "Actual target." }
    | VERB "protect" => model protect := exercise.protect => { explanation := "Main action." }
    | NOUN "records" .obj => model records := exercise.records => { explanation := "Actual governing target." }

open exercise in
private def observe (actor : ObjectId) : InstrumentalPathwaysCase :=
  ⟨⟨actor,.established,fun _ _ _ => .established,
    fun frame _ => if frame.predicate == some review then .established else .negated,
    fun _ _ _ => .established,fun _ => .dependency .obj,none⟩,fun _ target => if target.head == records then .established else .undetermined⟩

open exercise in
#guard fixture.retainedEditions.all fun edition =>
  let sources := (fixture.nativeSourcesAt edition).filter (fun src => src.reading.source.provision.paragraph == "1")
  sources.length == 1 && sources.all fun src =>
    [agencies,councils].all fun actor =>
      (src.instrumentalPathways (observe actor)).toOption.any fun rows =>
        rows.length == 4 &&
        rows.map (fun row => (row.governingTarget.head,row.frame.predicate,row.targets.map (·.observation))) ==
          [(records,some review,[.established]),(records,some audit,[.negated]),
           (rights,some review,[.undetermined]),(rights,some audit,[.negated])] &&
        rows.all (fun row => row.frame.subjectBindings? == row.governing.subjectBindings? &&
          row.frame.subjectBindings?.any (fun actual => actual.map (·.value) == [some agencies,some councils]) &&
          row.targets.map (·.target.head) == [files]) &&
        (src.instrumentalPathways (observe ⟨"unrelated"⟩)).toOption.any List.isEmpty

open exercise in
#guard ((fixture.nativeSourcesAt .enactedinitial).filter (fun src =>
    src.reading.source.provision.paragraph == "1")).any fun src =>
  let base := observe agencies
  let unavailable := { base with context := fun _ actual _ =>
    if actual.role == .advcl then .negated else .established }
  (src.instrumentalPathways unavailable).toOption.any fun rows =>
    rows.length == 4 && rows.all (fun row => row.applicability == .negated && row.targets.all (·.observation == .negated))

#guard ((fixture.nativeSourcesAt .enactedinitial).filter (fun src =>
    src.reading.source.provision.paragraph == "2")).any fun src =>
  (src.instrumentalPathways (observe exercise.agencies)).toOption.isNone

end NativeInstrumentalObservation

namespace CoordinatedContextReading
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
edition_family for registered "context-reading" titled "Context reading" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S governance source 1 "1"
      ({ conclusion := "Two coordinated clauses.", scopeNote := "The second clause does not name an actor.", value := some frames })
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
          | ADP .adjunction .obl retained_from .amendedlater
            , { description := "Alternative narrower scope."
                syntaxCandidates := [{
                  key := some `onlyFirst
                  fromTargets := [`bothActions]
                  target := `firstAction
                  reason := "Narrower possible attachment of the same legal basis." }] }
            | ADP "under"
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
open governance in
#guard fixture.retainedEditions.all fun ed =>
  (fixture.nativeSourcesAt ed).any fun source =>
    source.predicateFrames?.any fun frames =>
      frames.map (·.predicate) == [some maintain,some elect,some resolveIssue] &&
      (frames[0]?).any (fun first => first.subjectBinding?.any (·.value == some board)) &&
      (frames.drop 1).all (·.subjectBindings?.isNone)
open governance in
private def observations (source : NativeSentenceSource) (choice : Option Lean.Name) (evidence : FactStatus) :=
  (source.predicateObservations ⟨.observed (fun _ => .established),.established,
    fun _ argument _ => if argument.role == .obl then evidence else .undetermined,
    fun _ _ => .established,fun _ _ _ => .established,fun _ => .dependency .obj,none⟩ choice).toOption.map fun rows =>
      rows.map (·.applicability)
#guard (fixture.nativeSourcesAt .enactedinitial).any fun source =>
  observations source none .negated == some [.established,.negated,.negated] &&
  (source.predicateFramesForChoice? (some `onlyFirst)).isNone
#guard (fixture.nativeSourcesAt .amendedlater).any fun source =>
  observations source none .undetermined == some [.established,.undetermined,.undetermined] &&
  observations source (some `onlyFirst) .undetermined == some [.established,.undetermined,.established] &&
  (source.predicateFramesForChoice? (some `unknown)).isNone
/-- Move a reference to another real tree node covering the same text. The
selected origin must retain the actual node, not only its lexical span. -/
private def moveSameSpan (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    let note := label.cat.note.getD { description := "" }
    let changed := if note.syntaxRef == some `firstAction then
        some {note with syntaxRef := none}
      else if children.length == 1 && String.join (node.components.map (·.text)) == "electofficers" &&
        label.cat.linguistic == some (.lex .VERB) then
        some {note with syntaxRef := some `firstAction}
      else label.cat.note
    let result := match label with
      | .phrase cat kind => .phrase {cat with note := changed} kind
      | other => other
    RoseTree.node result children

#guard (fixture.nativeSourcesAt .amendedlater).any fun selected =>
  let changed := moveSameSpan selected.tree
  let raw : NativeSentenceSource := {selected with originCertificate := none}
  (selected.validatedOrigins?).any (fun q => q.originCertificate.isSome) &&
  (raw.validatedOrigins?).any (fun q =>
    q.originCertificate.isSome && q.checkedSyntaxAttachment? `onlyFirst == selected.checkedSyntaxAttachment? `onlyFirst) &&
  (selected.checkedSyntaxAttachment? `onlyFirst).any (fun original =>
    (changed.syntaxOrigins?).any (fun choices =>
      (choices.find? (·.key == `onlyFirst)).any (fun moved =>
        moved.target == original.target && moved.targetPath != original.targetPath))) &&
  (selected.tree.components.map (·.text)) == (changed.components.map (·.text)) &&
  ({selected with originCertificate := none, tree := changed}).checkedSyntaxAttachment? `onlyFirst == none &&
  ({selected with originCertificate := none, syntaxOrigins := none}).checkedSyntaxAttachment? `onlyFirst == none &&
  (fixture.nativeSourcesAt .enactedinitial).any (fun old =>
    ({selected with reading := old.reading}).checkedSyntaxAttachment? `onlyFirst == none)

formalized_article contrastFixture retained_from .enactedinitial where
  | S ordinary source 2 "1" model frame
    | NOUN "board" .nsubj => model actor : ObjectId := ⟨"contrast.board"⟩ => { explanation := "Ordinary actor." }
    | VERB "reviews" => model action : ObjectId := ⟨"contrast.review"⟩ => { explanation := "Ordinary action." }
    | NOUN "files" .obj => model object : ObjectId := ⟨"contrast.files"⟩ => { explanation := "Actual object." }
  | S entitlement source 2 "2" model frame
    | NOUN "board" .nsubj => model actor := ordinary.actor => { explanation := "Actual actor." }
    | AUX "may" .aux => model modality : NKind := .right => { explanation := "Independent right." }
    | VERB "review" => model action := ordinary.action => { explanation := "Actual action." }
    | NOUN "files" .obj => model object := ordinary.object => { explanation := "Actual object." }
  | S forbidden source 2 "3" model frame
    | NOUN "board" .nsubj => model actor := ordinary.actor => { explanation := "Actual actor." }
    | AUX "must not" .aux => model modality : NKind := .prohibition => { explanation := "Explicit prohibition." }
    | VERB "review" => model action := ordinary.action => { explanation := "Actual action." }
    | NOUN "files" .obj => model object := ordinary.object => { explanation := "Actual object." }

#guard (contrastFixture.nativeSourcesAt .enactedinitial).map (fun source =>
  source.predicateFrames?.map (List.map SourcePredicateFrame.modality?)) ==
  [some [none],some [some .right],some [some .prohibition]]

end CoordinatedContextReading

namespace NativeTargetSpecificObservation
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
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

private def cases (actor : ObjectId) (first second : FactStatus) : NativePredicateObservationCase := {
  party := actor
  scope := .established
  selector := fun frame => if frame.predicate == some actions.serve then .thematic .goal else .dependency .obj
  context := fun _ _ _ => .negated
  performed := fun _ _ => .established
  qualification := fun frame target edge =>
    if frame.predicate == some actions.improve && edge.modifier.value == actions.qualifier then
      if target.head == actions.records then first
      else if target.head == actions.notices then second else .undetermined
    else .undetermined }

#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  (fixture.nativeSourcesAt edition).any fun source =>
    [FactStatus.established,.negated,.undetermined].all fun first =>
      [FactStatus.established,.negated,.undetermined].all fun second =>
        (source.predicateObservations (cases actions.authority first second)).toOption.any fun rows =>
          rows.map (fun report => (report.frame.predicate,report.applicability,
            report.targets.map fun target => (target.target.head,target.observation,
              target.qualifications.map (·.status)))) ==
          [(some actions.improve,.established,
             [(actions.records,.established,[first]),(actions.notices,.established,[second])]),
           (some actions.serve,.established,[(actions.residents,.established,[])])] &&
          (source.predicateObservations (cases ⟨"fixture.target.wrong"⟩ first second)).toOption == some []

#guard (fixture.nativeSourcesAt .amendedlater).any fun source =>
  let changed : ClauseTree ReviewTypeBinding := source.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``actions.residents then node.withDependency .nmod else node
  source.tree.components.map (·.text) == changed.components.map (·.text) &&
    (({source with originCertificate := none, tree := changed}).predicateObservations
      (cases actions.authority .established .established)).toOption.isNone
end NativeTargetSpecificObservation


namespace NativeOuterQuantifierScope
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-outer-quantifier-scope" titled "Outer nominal quantifier scope" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S duty source 1 "1"
    | NOUN .nsubj
      | DET "all" .det => model universal : ScopeQuantifier := .universal => { explanation := "Quantifier over both actual classes." }
      | NOUN .any model governance := duty.modality
        | NOUN condition officers
          | NOUN "officers" => model officers : ObjectId := ⟨"fixture.scope.officers"⟩ => { explanation := "First subject class." }
        | CCONJ "or"
        | NOUN .conj condition agents
          | NOUN "agents" => model agents : ObjectId := ⟨"fixture.scope.agents"⟩ => { explanation := "Second subject class." }
    | AUX "must" .aux => model modality : NKind := .duty => { explanation := "Shared duty." }
    | VERB "review" => model review : ObjectId := ⟨"fixture.scope.review"⟩ => { explanation := "Actual action." }
    | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.scope.records"⟩ => { explanation := "Independent object." }

#guard fixture.retainedEditions.all fun edition =>
  (fixture.nativeSourcesAt edition).any fun selected =>
    (selected.predicateFrames?).any fun frames => frames.any fun frame =>
      (frame.argumentAt? .nsubj).any fun argument =>
        argument.nominalFrames.map (·.head) == [duty.officers, duty.agents] &&
        argument.nominalFrames.all (fun member =>
          (member.meaningBindingAt? member.headBinding.source .det SourceAtomicMeaning.quantifier?).any fun marker =>
            marker.value == .universal &&
              marker.declaration == ``duty.universal &&
              marker.source != member.headBinding.source) &&
        (frame.argumentAt? .obj).any (fun target =>
          target.nominalFrames.all fun member => (member.quantifierAt? member.headBinding.source).isNone)

#guard (fixture.nativeSourcesAt .amendedlater).any fun selected =>
  let changed : ClauseTree ReviewTypeBinding := selected.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``duty.universal then node.withDependency .advmod else node
  selected.tree.components.map (·.text) == changed.components.map (·.text) &&
    (!((({selected with originCertificate := none, tree := changed}).predicateFrames?).any fun (frames : List SourcePredicateFrame) =>
      frames.any fun (frame : SourcePredicateFrame) =>
        (frame.argumentAt? .nsubj).any fun (argument : SourceArgumentBinding) =>
          argument.nominalFrames.any fun member => (member.quantifierAt? member.headBinding.source).isSome))
end NativeOuterQuantifierScope

namespace NativeQualifiedProvisionMembers
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "native-qualified-provision-members" titled "Qualified provision members" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S protection source 1 "1" retained_from .enactedinitial through .enactedinitial
      source 1 "1" retained_from .amendedlater
      ({ conclusion := "Protection of actual members.", scopeNote := "Each selected edition owns its qualification scope.", value := some frame })
    | NOUN "agency" .nsubj => model agency : ObjectId := ⟨"fixture.qualified.agency"⟩ => { explanation := "Actual party." }
    | VERB as frame model duty := NKind.duty
      | ADP .adjunction .obl
        | ADP "under" => model legalBasis : NormativeBasis := .sourceRequired => { explanation := "Actual basis." }
        | NOUN .obl
          | NOUN "statute" .nmod => model statute : ObjectId := ⟨"fixture.qualified.statute"⟩ => { explanation := "Actual instrument." }
          | NOUN "provision" => model provision : ObjectId := ⟨"fixture.qualified.provision"⟩ => { explanation := "Actual provision." }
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

-- A rule effect selected by its conditions is not an independent modality.
#guard conditional.frame.query.tree.singlePredicateExtentModality?
  (sourceNode conditional.frame.query.name) conditional.frame.query.value == none
private def evidence (force citizen privateFact basis propertyFact claimFact : FactStatus)
    (party : ObjectId := protection.agency) : ProvisionQualifiedMemberCase where
  scope := force
  party
  participant := .obj
  legalBasis law provision act _ :=
    if law == protection.statute && provision == protection.provision && act == protection.protect then basis else .negated
  qualification := {
    candidate := party
    member binding _ := if binding.value == some protection.propertyRight then propertyFact else claimFact
    modifier owner binding _ :=
      if binding.value == some protection.citizen then citizen
      else if binding.value == some protection.asset then .established
      else if binding.value == some protection.historicalPrivate &&
        (owner.value == some protection.asset || owner.value == some protection.propertyRight)
        then privateFact else .negated
    predicate _ _ _ := .undetermined }

private def statuses := [FactStatus.established, .negated, .undetermined]

-- The source projection, not a caller-supplied edition branch, chooses
-- the actual member count and local restriction.
#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (protection.frame.queryAt edition).any fun query =>
    statuses.all fun force => statuses.all fun citizen => statuses.all fun privateFact =>
      statuses.all fun basis => statuses.all fun propertyFact => statuses.all fun claimFact =>
        let common := force.and (citizen.and basis)
        (query.evaluate (evidence force citizen privateFact basis propertyFact claimFact)).toOption.any fun (kind,rows) =>
          kind == .duty &&
          rows.map (fun row => (row.member.value,row.status)) ==
            (if edition == .enactedinitial then
              [(some protection.historicalClaim, common.and (privateFact.and claimFact))]
             else [(some protection.propertyRight, common.and (privateFact.and propertyFact)),
                (some protection.currentClaim, common.and claimFact)])

#guard (protection.frame.queryAt .amendedlater).any fun query =>
  let facts := evidence .established .established .negated .established .established .established
  let moved : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``protection.currentPrivate then node.withDependency .obj else node
  query.tree.components.map (·.text) == moved.components.map (·.text) &&
    ({ query with originCertificate := none, tree := moved }.evaluate facts).toOption.isNone &&
    (query.evaluate {facts with party := ⟨"fixture.unrelated"⟩}).toOption.any (fun ((_,rows) : NKind × List NormativeMemberReport) => rows.all (fun row : NormativeMemberReport => row.status == FactStatus.negated)) &&
    (query.evaluate {facts with legalBasis := fun _ _ _ _ => .undetermined}).toOption.any
      (fun ((_,rows) : NKind × List NormativeMemberReport) => rows.map NormativeMemberReport.status == [FactStatus.negated,FactStatus.undetermined])

#guard (protection.frame.queryAt .amendedlater).any fun newer =>
  (protection.frame.queryAt .enactedinitial).any fun older =>
    ({ newer with selectedProvision := older.selectedProvision }.evaluate
      (evidence .established .established .established .established .established .established)).toOption.isNone
-- An unchanged lexical source with missing or conflicting typed modalities
-- cannot acquire a normative result from wording alone.
#guard (protection.frame.queryAt .amendedlater).any fun query =>
  let facts := evidence .established .established .established .established .established .established
  let mutate := fun conflict => query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains (sourceNode query.name) then
      if conflict then node.withSourcePayload `fixture.conflictingMode none none (some (.modality .prohibition))
      else node.annotate (fun cat => { cat with payloads := cat.payloads.filter (fun b => b.meaning != some (.modality .duty)) })
    else node
  [false,true].all fun conflict =>
    let altered : ClauseTree ReviewTypeBinding := mutate conflict
    query.tree.components.map (·.text) == altered.components.map (·.text) &&
      ({query with tree := altered, originCertificate := none}.evaluate facts).toOption.isNone
-- The actual old nested owner is distinct from the right. Reject a
-- fabricated source path, unreachable owner, reordered nested edge,
-- duplicate exact edge, cross-member attachment, and cycle.
#guard (protection.frame.queryAt .enactedinitial).any fun old =>
  (protection.frame.queryAt .amendedlater).any fun current => Id.run do
    let facts := (evidence .established .established .established .established .established .established).qualification
    let some oldArgument := old.value.argumentAt? .obj | return false
    let [member] := oldArgument.nominalStructure | return false
    let some head := member.headBinding | return false
    let some nested := member.attachments.find? (fun edge => edge.governed.any (fun b =>
      b.value == some protection.asset)) | return false
    let some owner := nested.governed | return false
    let some revised := current.value.argumentAt? .obj | return false
    let some claim := revised.nominalStructure.find? (fun value =>
      value.headBinding.any (fun b => b.value == some protection.currentClaim)) | return false
    let wrongPath := {nested with governedSource := member.headSource}
    let wrongOwner := {nested with governed := some {owner with source := member.headSource}}
    let cycle := {nested with facet := some (.bound head)}
    return (facts.assess old.tree member).toOption.any (·.status == .established) &&
      ([ {member with attachments := nested :: member.attachments.filter (· != nested)},
        {member with attachments := member.attachments.map (fun edge => if edge == nested then wrongPath else edge)},
        {member with attachments := member.attachments.map (fun edge => if edge == nested then wrongOwner else edge)},
        {member with attachments := member.attachments ++ [nested]},
        {member with attachments := member.attachments ++ [cycle]} ] : List SourceNominalMember).all
        (fun value => (facts.assess old.tree value).toOption.isNone) &&
      (facts.assess current.tree {claim with attachments := claim.attachments ++ [nested]}).toOption.isNone

-- The same actual source plan is reusable without a source traversal per case.
#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (protection.frame.queryAt edition).any fun q =>
    (q.prepareProvisionQualifiedMembers .obj).toOption.any fun plan =>
      statuses.all fun state =>
        let facts := evidence .established .established state .established .established .established
        (q.evaluate facts).toOption == (plan.evaluate facts).toOption

#guard (protection.frame.queryAt .amendedlater).any fun q =>
  ({q with selectedProvision := none}).prepareProvisionQualifiedMembers .obj |>.toOption.isNone
-- A root directly exposing the derived frame and its named selector own
-- the same typed model, source tree and provision in every real edition.
#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (protection.queryAt edition).any fun sentence =>
    (protection.frame.queryAt edition).any fun named =>
      sentence.value.expected == named.value &&
      sentence.tree.grammar == named.tree.grammar &&
      sentence.reading.source == named.reading.source &&
      sentence.selectedProvision == named.selectedProvision &&
      (SourceQuery.retainedNodeIn? sentence (Lean.Name.mkSimple "missingField") none sentence.value.expected).isNone

#guard (protection.queryAt .amendedlater).any fun current =>
  (protection.queryAt .enactedinitial).any fun old =>
    (protection.frame.queryAt .amendedlater).any fun named =>
      (SourceQuery.retainedNodeIn? {current with selectedProvision := old.selectedProvision}
        (sourceNode named.name) none current.value.expected).isNone

-- The same declared source still verifies its actual anchor geometry,
-- not just the lexical printing. Removing the required anchor cannot
-- feed either root or named selection.
#guard (protection.queryAt .amendedlater).any fun source =>
  let altered : ClauseTree ReviewTypeBinding := source.tree.fold fun label children =>
    let label := match label with
      | .terminal cat word =>
        if cat.fields.contains ``protection.currentPrivate then
          .terminal {cat with anchor := none, tokenLayout := .token} word
        else label
      | _ => label
    RoseTree.node label children
  altered.components.map (·.text) == source.tree.components.map (·.text) &&
    (protection.retainedSource.evaluate .amendedlater altered).isNone
end NativeQualifiedProvisionMembers
