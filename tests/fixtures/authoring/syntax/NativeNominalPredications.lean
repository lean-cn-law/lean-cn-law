import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.Evidence.Proofs
import CnLaw.Kernel.Syntax.Tree.SharedAdjunct.Proofs
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeNominalPredications
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "native-nominal-predication" titled "Native nominal predication" where
  enacted ("initial", 20260101)
formalized_article predicationFixture retained_from .enactedinitial where
  | S eligibility source 1 "1" model rule := eligibility.kind
    | NOUN .nsubj condition head
      | VERB .adjunction .acl
        | ADJ "joint" .advmod => model joint : ObjectId := ⟨"fixture.joint"⟩ => { explanation := "Actual manner." }
        | ADV "lawfully" .advmod => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Actual additional qualification." }
        | VERB "operate" => model operation : ObjectId := ⟨"fixture.operation"⟩ => { explanation := "Actual qualifying action." }
        | PART "which", { explanation := "Relative clause marker." }
      | NOUN "enterprise" => model head : ObjectId := ⟨"fixture.enterprise"⟩ => { explanation := "Actual governed member." }
    | VERB "comply" => model kind : NKind := .duty => { explanation := "Actual obligation." }

#guard (eligibility.syntax.qualifiedNominalAt `head) == some
  (eligibility.head, [eligibility.operation, eligibility.joint, eligibility.lawful])
#guard [FactStatus.established, .negated, .undetermined].all fun status =>
  (eligibility.rule.query.evaluate (⟨.established, {
    participant := ⟨"fixture.party"⟩
    unqualified := fun _ _ => .established
    qualified := fun _ subject facet =>
      if subject != eligibility.head then .negated
      else if facet == eligibility.operation then status else .established
  }⟩ : RuleCase QualifiedNominalEvidence)).toOption.map (·.status) == some status
#guard
  let altered : ClauseTree ReviewTypeBinding := eligibility.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``eligibility.joint then node.withDependency .obj else node
  altered.components.map (·.text) == eligibility.syntax.components.map (·.text) &&
    (altered.qualifiedNominalAt `head).isNone
#guard
  let altered : ClauseTree ReviewTypeBinding := eligibility.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``eligibility.joint then node.withObjectBinding none else node
  altered.components.map (·.text) == eligibility.syntax.components.map (·.text) &&
    (altered.qualifiedNominalAt `head).isNone
end NativeNominalPredications

namespace NestedNominalPredication
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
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
          | PART "of", { explanation := "Nominal relation." }
        | NOUN
          | NOUN "approval" => model approval : ObjectId := ⟨"fixture.approval"⟩ => { explanation := "Actual decision object." }
          | CCONJ "and"
          | NOUN "withdrawal" .conj => model withdrawal : ObjectId := ⟨"fixture.withdrawal"⟩ => { explanation := "Actual decision object." }
#guard authority.frame.membersAt? .obj == some [authority.approval, authority.withdrawal]
#guard
  let altered : ClauseTree ReviewTypeBinding := authority.syntax.fold fun label children =>
    let n : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .acl then n.withDependency .nmod else n
  altered.components.map (·.text) == authority.syntax.components.map (·.text) &&
    (altered.predicateFrameFor? ``authority.frame).isNone
end NestedNominalPredication

namespace NativeNominalizedAction
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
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

private def validFrame (frame : SourcePredicateFrame) : Bool :=
  frame.predicate == some assurance.action &&
  frame.membersAt? .nsubj == none &&
  frame.membersAt? .obj == some [assurance.resource] &&
  (frame.singleBindingAt? .advmod).any (fun b => b.value == some assurance.reasonable) &&
  (frame.argumentAt? .obj).any fun argument =>
    argument.nominalFrames.any fun nominal =>
      nominal.head == assurance.resource &&
      (nominal.modifierAt? .amod).map (·.value) == some assurance.natural

#guard [Edition.enactedinitial, .amendedlater].all fun e =>
  (assurance.usage.queryAt e).any fun q =>
    (q.evaluate SourceNodeCase.selected).toOption.any fun result =>
      validFrame result.model.expected
#guard
  let tree := assurance.syntax
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``assurance.reasonable then node.withDependency .obj else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    !(changed.predicateFrameFor? ``assurance.usage).any validFrame
end NativeNominalizedAction

namespace NativeNestedPredicateProjection
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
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
#guard implement.actions.map (·.predicate) == [some implement.apply, some implement.build] &&
  implement.actions.all (fun frame => frame.membersAt? .nsubj == some [implement.agency]) &&
  (implement.actions[0]?).any (fun frame => frame.clauseAt? .xcomp == some implement.content.source) &&
  (implement.actions[1]?).any (fun frame => frame.membersAt? .obj == some [implement.system])
#guard implement.content.predicate == some implement.govern &&
  implement.content.membersAt? .obj == some [implement.matters] &&
  (implement.content.singleBindingAt? .obl).bind (·.value) == some implement.law
#guard
  let original := implement.syntax
  let crossed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .obl && !children.isEmpty then node.withDependency .obj else node
  original.components.map (·.text) == crossed.components.map (·.text) &&
    (crossed.predicateFrameFor? ``implement.content).isNone
end NativeNestedPredicateProjection

namespace NativeProvisionAction
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "native-provision-action" titled "Source-authorized action" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S authorize source 1 "1"
    model rule
    | NOUN "agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual actor." }
    | VERB
      | AUX "may" .aux => model modality : NKind := .permission => { explanation := "Permitted, not performed." }
      | ADP .adjunction .obl
        | ADP "under" => model legalBasis : NormativeBasis := .sourceRequired => { explanation := "Requires legal authority." }
        | NOUN .obl
          | NOUN "statute" .nmod => model statute : ObjectId := ⟨"fixture.statute"⟩ => { explanation := "Actual instrument." }
          | NOUN "provision" => model provision : ObjectId := ⟨"fixture.provision"⟩ => { explanation := "Actual provision." }
      | VERB "transfer" => model transfer : ObjectId := ⟨"fixture.transfer"⟩ => { explanation := "Actual conduct." }
      | NOUN .obj
        | NOUN "parcel" => model parcel : ObjectId := ⟨"fixture.parcel"⟩ => { explanation := "First target." }
        | CCONJ "and"
        | NOUN "building" .conj => model building : ObjectId := ⟨"fixture.building"⟩ => { explanation := "Second target." }

#guard authorize.rule.legalProvision? == some (authorize.statute, authorize.provision)
#guard
  let facts := ProvisionActionCase.mk .established .obj
    (fun action target => if action == authorize.transfer && target == authorize.parcel then .established else .negated)
    (fun law provision action target => if law == authorize.statute && provision == authorize.provision &&
      action == authorize.transfer && target == authorize.parcel then .established else .undetermined)
  (authorize.rule.query.evaluate facts).toOption.any fun (kind, results) =>
    kind == .permission && results.map (fun report => (report.member.value, report.status)) ==
      [(some authorize.parcel, .established), (some authorize.building, .negated)]
#guard
  let query := authorize.rule.query
  let facts := ProvisionActionCase.mk .established .obj (fun _ _ => .established) (fun _ _ _ _ => .established)
  let changed : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``authorize.statute then node.withDependency .amod else node
  query.tree.components.map (·.text) == changed.components.map (·.text) &&
    ({ query with originCertificate := none, tree := changed }.evaluate facts).toOption.isNone &&
    (changed.predicateFrameFor? ``authorize.rule).any fun frame =>
      frame.legalProvision?.isNone &&
      ({ query with originCertificate := none, tree := changed, value := frame }.evaluate facts).toOption.isNone

end NativeProvisionAction

namespace CopularSharedSubject
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "copular-shared-subject" titled "Shared subject and qualified nominal predications" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S identity source 1 "1"
    | PROPN "Office" .nsubj => model office : ObjectId := ⟨"fixture.office"⟩ => { explanation := "Actual subject." }
    | PUNCT ","
    | S as frames
      | S
        | AUX "is" .cop, { explanation := "Copula.", value := .fromSyntax }
        | NOUN
          | NOUN .nmod
            | NOUN "council" => model council : ObjectId := ⟨"fixture.council"⟩ => { explanation := "Principal." }
            | PART "'s" .case, { explanation := "Genitive marker.", value := .fromSyntax }
          | NOUN "executor" => model executive : ObjectId := ⟨"fixture.executor"⟩ => { explanation := "Qualified role." }
      | PUNCT ","
      | S .conj
        | AUX "is" .cop, { explanation := "Copula.", value := .fromSyntax }
        | NOUN
          | ADJ "highest" .amod => model rank : ObjectId := ⟨"fixture.rank"⟩ => { explanation := "Independent qualification." }
          | NOUN "agency" => model agency : ObjectRef  := (.category ⟨"fixture.org"⟩ ⟨"fixture.agency"⟩) => { explanation := "Predicated legal category." }
  | S contrast source 2 "1"
    | PROPN "Office" .nsubj => model office : ObjectId := ⟨"fixture.office"⟩ => { explanation := "Overt outer subject." }
    | S as frames
      | S
        | AUX "is" .cop, { explanation := "Copula.", value := .fromSyntax }
        | NOUN "executor" => model executive : ObjectId := ⟨"fixture.executor"⟩ => { explanation := "First role." }
      | CCONJ "and"
      | S .conj
        | PROPN "Board" .nsubj => model board : ObjectId := ⟨"fixture.board"⟩ => { explanation := "Independent local subject." }
        | AUX "is" .cop, { explanation := "Copula.", value := .fromSyntax }
        | NOUN "authority" => model authority : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Separate role." }

private def actualFrames (frames : List SourcePredicateFrame) : Bool :=
  match frames with
  | [execution, administration] =>
    execution.subjectBinding?.bind (·.value) == some identity.office &&
    execution.subjectBinding?.map (·.source) == administration.subjectBinding?.map (·.source) &&
    execution.predicate == some identity.executive &&
    execution.nominalHead.any (fun head => head.resolution == .complete &&
      head.attachments.any (fun edge => edge.role == .nmod &&
        edge.governedSource == head.headSource &&
        (match edge.facet with | some (.bound binding) => binding.value == some identity.council | _ => false))) &&
    administration.headBinding.bind (·.referent) == some identity.agency &&
    administration.nominalHead.any (fun head => head.resolution == .complete &&
      head.attachments.any (fun edge => edge.role == .amod &&
        edge.governedSource == head.headSource &&
        (match edge.facet with | some (.bound binding) => binding.value == some identity.rank | _ => false)))
  | _ => false

#guard actualFrames identity.frames
#guard [Edition.enactedinitial, .amendedlater].all fun e =>
  (identity.frames.queryAt e).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun result => actualFrames result.model.expected
#guard contrast.frames.map (fun frame => frame.subjectBinding?.bind (·.value)) == [some contrast.office, some contrast.board]
#guard
  let source := identity.syntax
  let changed : ClauseTree ReviewTypeBinding := source.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .conj then node.withDependency .ccomp else node
  changed.components.map (·.text) == source.components.map (·.text) &&
  (changed.predicateFramesFor? ``identity.frames).isNone &&
  ((changed.predicateFrameAt? ⟨[2,2]⟩).any fun f => f.subjectBinding?.isNone)
#guard
  let source := identity.syntax
  let changed : ClauseTree ReviewTypeBinding := source.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .nsubj then node.withDependency .obj else node
  changed.components.map (·.text) == source.components.map (·.text) &&
  (changed.predicateFramesAt? ⟨[2]⟩).all (fun frames => frames.all (fun f => f.subjectBinding?.isNone))
#guard
  let source := identity.syntax
  let changed : ClauseTree ReviewTypeBinding := source.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .nmod then node.withDependency .obj else node
  changed.components.map (·.text) == source.components.map (·.text) &&
  (changed.predicateFrameAt? ⟨[2,0]⟩).any (fun frame =>
    frame.predicate == some identity.executive &&
    frame.nominalHead.any (fun head => head.resolution == .unresolved &&
      !head.attachments.any (fun edge => edge.role == .nmod)))
end CopularSharedSubject

namespace PronominalArguments
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "pronominal-arguments" titled "Actual pronominal argument roles" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S antecedent source 1 "1"
    | NOUN "committee" => model body : ObjectRef :=
        (.category ⟨"fixture.organ"⟩ ⟨"fixture.committee"⟩) => { explanation := "Interpreted legal category." }
    | VERB "acts", { explanation := "Independent source." }
  | S roles source 2 "1" model frame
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

private def valid (f : SourcePredicateFrame) : Bool :=
  f.subjectBinding?.bind (·.referent) == some roles.actor &&
  f.predicate == some roles.action && f.membersAt? .obj == some [roles.target] &&
  (f.singleBindingAt? .obl).bind (·.referent) == some roles.intermediary &&
  (f.singleBindingAt? .obj).map (·.source) != (f.singleBindingAt? .obl).map (·.source)

#guard valid roles.frame
#guard [Edition.enactedinitial, .amendedlater].all fun edition =>
  (roles.frame.queryAt edition).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun result => valid result.model.expected
#guard nominal.qualified.head == nominal.head &&
  nominal.qualified.qualifiers == [nominal.owner]
#guard
  let tree := roles.syntax
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``roles.target then node.withObjectBinding none else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    (changed.predicateFrameFor? ``roles.frame).isNone
#guard
  let tree := roles.syntax
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``roles.target then node.withDependency .obl else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    !(changed.predicateFrameFor? ``roles.frame).any valid
end PronominalArguments

namespace TypedCopulaFixture
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "typed-copula" titled "Typed copula" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S status source 1 "1" model frame
    | NOUN "council" .nsubj => model actor : ObjectRef := (.category ⟨"fixture.classes"⟩ ⟨"fixture.council"⟩) => { explanation := "Actual subject." }
    | AUX "is" .cop => model classification : NKind := .definition => { explanation := "The actual legal effect." }
    | NOUN
      | ADJ "highest" .amod => model rank : ObjectId := ⟨"fixture.rank"⟩ => { explanation := "Actual qualification." }
      | NOUN "body" => model body : ObjectId := ⟨"fixture.body"⟩ => { explanation := "Actual predicate." }
  | S neutral source 2 "1" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.otherActor"⟩ => { explanation := "Actual subject." }
    | AUX "is" .cop, { explanation := "Grammar alone is not modality." }
    | NOUN "body" => model body : ObjectId := ⟨"fixture.otherBody"⟩ => { explanation := "Actual predicate." }
#guard [Edition.enactedinitial, .amendedlater].all fun e =>
  (status.frame.queryAt e).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun r =>
      let f := r.model.expected
      f.predicate == some status.body && f.subjectBinding?.bind (·.referent) == some status.actor &&
      (f.modalityBinding?).any (fun b => b.value == .definition &&
        b.source == ⟨[1]⟩ && b.dependency == some .cop && b.declaration == ``status.classification)
#guard neutral.frame.modality?.isNone
#guard
  let tree := status.syntax
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``status.classification then node.withDependency .obj else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    (changed.predicateFrameFor? ``status.frame).all (fun f => f.modality?.isNone)
end TypedCopulaFixture

namespace NativeWholeClausalArguments
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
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
  | S reporting source 1 "2" model frame
    | NOUN "authority" .nsubj => model authority := duties.authority => { explanation := "Actual actor." }
    | VERB "reports" => model reports : ObjectId := ⟨"fixture.whole.report"⟩ => { explanation := "Governing predicate." }
    | S .ccomp model contents : ObjectId := ⟨"fixture.whole.contents"⟩
      | NOUN "staff" .nsubj => model staff := duties.staff => { explanation := "Inner subject." }
      | VERB "train" => model train := duties.train => { explanation := "Inner predicate." }
  | S precondition source 1 "3" model frame
    | S .csubj model conduct : ObjectId := ⟨"fixture.whole.conduct"⟩
      | VERB "train" => model train := duties.train => { explanation := "Actual subject clause's inner head." }
    | AUX "is" .cop, { explanation := "Only grammar.", value := .fromSyntax }
    | NOUN "required" => model requirement : ObjectId := ⟨"fixture.whole.requirement"⟩ => { explanation := "Actual nominal predicate." }
  | S unresolved source 1 "4" model frame
    | NOUN "authority" .nsubj => model authority := duties.authority => { explanation := "Actual actor." }
    | VERB
      | VERB "organize" => model organize := duties.organize => { explanation := "Independent action." }
      | VERB .xcomp
        | VERB "hire" => model hire := duties.hire => { explanation := "Only an inner predicate, no whole-clause identity." }
        | NOUN "staff" .obj => model staff := duties.staff => { explanation := "Inner object is not the clause." }

private def wholeValid (frames : List SourcePredicateFrame) : Bool :=
  match frames with
  | [first,second] =>
    first.predicate == some duties.organize && second.predicate == some duties.encourage &&
      first.memberBindingsAt? .xcomp == none && second.memberBindingsAt? .xcomp == none &&
      (first.membersFor? (.dependency .xcomp)).any (fun bindings =>
        bindings.map (·.value) == [some duties.hiring] &&
        bindings.map (·.source) == (first.clauseAt? .xcomp).toList) &&
      (second.membersFor? (.dependency .xcomp)).any (fun bindings =>
        bindings.map (·.value) == [some duties.training] &&
        bindings.map (·.source) == (second.clauseAt? .xcomp).toList) &&
      first.clauseAt? .xcomp != second.clauseAt? .xcomp
  | _ => false

#guard wholeValid duties.frames
#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  (duties.frames.queryAt edition).any (fun selected => wholeValid selected.value)
#guard (reporting.frame.membersFor? (.dependency .ccomp)).any (fun b =>
  b.map (·.value) == [some reporting.contents] &&
  b.map (·.source) == (reporting.frame.clauseAt? .ccomp).toList)
#guard (precondition.frame.membersFor? (.dependency .csubj)).any (fun b =>
  b.map (·.value) == [some precondition.conduct] &&
  b.map (·.source) == (precondition.frame.clauseAt? .csubj).toList)
#guard (unresolved.frame.membersFor? (.dependency .xcomp)).isNone

private def inspect (actor : ObjectId) (first second : FactStatus) : PredicateMemberCase :=
  ⟨actor, .dependency .xcomp, fun frame member =>
    if frame.predicate == some duties.organize && member.value == some duties.hiring then first
    else if frame.predicate == some duties.encourage && member.value == some duties.training then second
    else .undetermined, some .established⟩

#guard [FactStatus.established,.negated,.undetermined].all fun first =>
  [FactStatus.established,.negated,.undetermined].all fun second =>
    (duties.frames.query.evaluate (inspect duties.authority first second)).toOption.any fun rows =>
      rows.map (fun (frame, members) => (frame.predicate, members.map (·.status))) ==
      [(some duties.organize,[first]), (some duties.encourage,[second])]

#guard (duties.frames.query.evaluate (inspect ⟨"fixture.whole.wrong"⟩ .established .established)).toOption.any
  (fun rows => rows.length == 2 && rows.all (fun (_,members) => members.map (·.status) == [.negated]))

#guard
  let q := duties.frames.query
  let changed : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``duties.training then node.withDependency .advcl else node
  q.tree.components.map (·.text) == changed.components.map (·.text) &&
    ({ q with originCertificate := none, tree := changed }.evaluate
      (inspect duties.authority .established .established)).toOption.isNone
end NativeWholeClausalArguments

namespace NativeModifierParticle
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "native-modifier-particle" titled "Marked particle and actual lexical modifier" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S marked source 1 "1" model frame
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.marker.authority"⟩ => { explanation := "Actual actor." }
    | VERB "requires" => model requires : ObjectId := ⟨"fixture.marker.requires"⟩ => { explanation := "Main predicate." }
    | NOUN "filing" .obj => model filing : ObjectId := ⟨"fixture.marker.filing"⟩ => { explanation := "Actual object." }
    | VERB .adjunction .advcl
      | PART "to" .mark, { explanation := "Only infinitival marking.", value := .fromSyntax }
      | VERB "act" => model act : ObjectId := ⟨"fixture.marker.act"⟩ => { explanation := "The actual lexical modifier." }
  | S compound source 1 "2" model frame
    | NOUN "authority" .nsubj => model authority := marked.authority => { explanation := "Actual actor." }
    | VERB "requires" => model requires := marked.requires => { explanation := "Main predicate." }
    | NOUN "filing" .obj => model filing := marked.filing => { explanation := "Actual object." }
    | VERB .adjunction .advcl
      | PART "to" .mark, { explanation := "Only infinitival marking.", value := .fromSyntax }
      | VERB "act" => model act := marked.act => { explanation := "First real lexical operand." }
      | CCONJ "and"
      | VERB "report" .conj => model report : ObjectId := ⟨"fixture.marker.report"⟩ => { explanation := "Second real lexical operand, not a marker." }

#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  (marked.frame.queryAt edition).any fun q =>
    (q.value.argumentAt? .advcl).any fun argument =>
      argument.bindings.any (fun bound =>
        bound.value == some marked.act && bound.source == argument.source * ⟨[1]⟩)
#guard (compound.frame.argumentAt? .advcl).any (fun argument => argument.bindings.isEmpty)

#guard
  let q := marked.frame.query
  let wrong : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.linguistic == some (.lex .PART) then node.withDependency .obj else node
  q.tree.components.map (·.text) == wrong.components.map (·.text) &&
    (wrong.predicateFrameFor? ``marked.frame).any (fun frame =>
      (frame.argumentAt? .advcl).any (fun argument => argument.bindings.isEmpty))
end NativeModifierParticle
