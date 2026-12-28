import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeMixedPredicateScope
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "mixed-predicate-scope" titled "Actual shared objects and local modality" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S mixed source 1 "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Actual shared subject." }
    | VERB as bothActions
      | VERB
        | VERB "inspect" => model first : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual verb without this modal." }
        | CCONJ "and"
        | VERB .conj as secondAction
          | AUX "may" .aux => model modal : NKind := .power => { explanation := "Applies only to second actual occurrence." }
          | VERB "inspect" => model second := mixed.first => { explanation := "Same action identity, independent source occurrence." }
      | NOUN "document" .obj => model document : ObjectId := ⟨"fixture.document"⟩ => { explanation := "Actual shared object." }
    | PUNCT "."
  | S outside source 1 "2"
    | NOUN "other" => model externalObject : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Different actual source." }
    | PUNCT "."

private def valid (frames : List SourcePredicateFrame) : Bool :=
  match frames with
  | [first, second] =>
    first.predicate == some mixed.first && second.predicate == some mixed.second &&
      first.headSource != second.headSource &&
      [first,second].all (fun f =>
        f.membersAt? .nsubj == some [mixed.authority] &&
        f.membersAt? .obj == some [mixed.document] &&
        (f.arguments.filter (·.role == .obj)).length == 1) &&
      (first.argumentAt? .obj).map (·.source) == (second.argumentAt? .obj).map (·.source) &&
      first.modality?.isNone && second.modality? == some .power
  | _ => false

#guard [Edition.enactedinitial,Edition.amendedlater].all fun e =>
  match fixture.nativeSourcesAt e with
  | [actual,other] =>
      actual.predicateFrames?.any valid &&
      ({ actual with reading := other.reading }).predicateFrames?.isNone
  | _ => false

#guard Id.run do
  let some selected := (fixture.nativeSourcesAt .amendedlater).head? | return false
  let changed : ClauseTree ReviewTypeBinding := selected.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``mixed.document then node.withDependency .advmod else node
  return selected.tree.components.map (·.text) == changed.components.map (·.text) &&
    !(({ selected with originCertificate := none, tree := changed }).predicateFrames?.any valid)

#guard Id.run do
  let some selected := (fixture.nativeSourcesAt .amendedlater).head? | return false
  let changed : ClauseTree ReviewTypeBinding := selected.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``mixed.modal then node.withDependency .advmod else node
  return selected.tree.components.map (·.text) == changed.components.map (·.text) &&
    !(({ selected with originCertificate := none, tree := changed }).predicateFrames?.any valid)


-- The actual mixed source already determines unique head and shared
-- argument geometry. Bind the diagnostic names to those exact existing
-- phrases, not to a new nested grammar or a second model declaration.
private def withScopeNames (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding := tree.fold fun label children =>
  let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
  if children.any (fun child => child.value.cat.fields.contains ``mixed.second) then
    node.annotate (fun cat => { cat with fields := cat.fields ++ [`localOwningPhrase] })
  else if children.any (fun child => child.value.cat.fields.contains ``mixed.first) then
    node.annotate (fun cat => { cat with fields := cat.fields ++ [`bothOwningPhrase] })
  else node

#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  match fixture.nativeSourcesAt edition with
  | [actual,other] =>
    (actual.predicateFrames?).any (fun frames =>
      match frames with
      | [first,second] =>
        let named := {actual with originCertificate := none, tree := withScopeNames actual.tree}
        named.tree.components.map (·.text) == actual.tree.components.map (·.text) &&
        (named.tree.fieldOccurrence? `localOwningPhrase).isSome &&
        (named.tree.fieldOccurrence? `bothOwningPhrase).isSome &&
        named.nativeFrameFor? ``mixed.first == some first &&
        named.nativeFrameFor? ``mixed.second == some second &&
        actual.nativeFrameFor? ``mixed.secondAction == some second &&
        actual.nativeFrameFor? ``mixed.bothActions == none &&
        mixed.secondAction.headSource == second.headSource &&
        named.nativeFrameFor? `localOwningPhrase == some second &&
        named.nativeFrameFor? `bothOwningPhrase == none &&
        named.nativeFrameFor? ``mixed.document == none &&
        named.nativeFrameFor? ``mixed.authority == none &&
        named.nativeFrameFor? ``outside.externalObject == none &&
        other.nativeFrameFor? `localOwningPhrase == none &&
        ({ named with reading := other.reading }).nativeFrameFor? `localOwningPhrase == none
      | _ => false)
  | _ => false

end NativeMixedPredicateScope

-- Independent actual author-level positive: ordinary named owning phrase
-- resolves the full sentence with its external subject and local object.
namespace NativeNamedOwningScope
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "named-owning-predicate-scope" titled "Named actual predicate phrase" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S simple source 1 "1"
    | NOUN "authority" .nsubj =>
        model actor : ObjectId := ⟨"fixture.owning.authority"⟩ => { explanation := "Actual external subject." }
    | VERB as owning
      | VERB "inspect" =>
          model act : ObjectId := ⟨"fixture.owning.inspect"⟩ => { explanation := "Actual lexical head." }
      | NOUN "document" .obj =>
          model matter : ObjectId := ⟨"fixture.owning.document"⟩ => { explanation := "Actual local object." }
    | PUNCT "."

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (fixture.nativeSourcesAt edition).any fun source =>
    (source.nativeFrameFor? ``simple.owning).any fun frame =>
      source.nativeFrameFor? ``simple.act == some frame &&
      frame.headSource == simple.owning.headSource &&
      frame.predicate == some simple.act &&
      frame.membersAt? .nsubj == some [simple.actor] &&
      frame.membersAt? .obj == some [simple.matter] &&
      (source.nativeFrameFor? ``simple.matter).isNone
end NativeNamedOwningScope

namespace NativeIntransitivePredicateScope
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "intransitive-predicate-scope" titled "Native intransitive and nested predicate scopes" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S alone source 1 "1"
    | NOUN "person" .nsubj => model actor : ObjectId := ⟨"fixture.intrans.actor"⟩ => { explanation := "Actual participant." }
    | VERB as owning
      | VERB "wait" => model wait : ObjectId := ⟨"fixture.intrans.wait"⟩ => { explanation := "Single intransitive action." }
    | PUNCT "."
  | S nested source 1 "2"
    | NOUN "person" .nsubj => model actor := alone.actor => { explanation := "Common subject." }
    | VERB as actions
      | VERB as firstScope
        | VERB "wait" => model first := alone.wait => { explanation := "First intransitive head." }
      | CCONJ "and"
      | VERB .conj as laterScopes
        | VERB as secondScope
          | AUX "may" .aux => model permission : NKind := .power => { explanation := "Second action only." }
          | VERB "rest" => model second : ObjectId := ⟨"fixture.intrans.rest"⟩ => { explanation := "Second head." }
        | CCONJ "or"
        | VERB .conj as thirdScope
          | VERB "leave" => model third : ObjectId := ⟨"fixture.intrans.leave"⟩ => { explanation := "Third head without borrowed modality." }
    | PUNCT "."
  | S words source 1 "3"
    | VERB as lexicalWords
      | VERB "wait" => model word1 := alone.wait => { explanation := "Lexical list item, not a clause." }
      | CCONJ "or"
      | VERB "rest" .conj => model word2 := nested.second => { explanation := "Lexical list item." }
  | S nouns source 1 "4"
    | NOUN as ordinaryWords
      | NOUN "paper" => model paper : ObjectId := ⟨"fixture.intrans.paper"⟩ => { explanation := "Ordinary nominal list." }
      | CCONJ "and"
      | NOUN "ink" .conj => model ink : ObjectId := ⟨"fixture.intrans.ink"⟩ => { explanation := "Ordinary nominal list." }

#guard words.lexicalWords == [words.word1,words.word2]
#guard nouns.ordinaryWords == [nouns.paper,nouns.ink]
#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  match fixture.nativeSourcesAt edition with
  | [single,group,_,_] =>
    (single.nativeFrameFor? ``alone.owning).any (fun frame =>
      single.nativeFrameFor? ``alone.wait == some frame &&
      frame.membersAt? .nsubj == some [alone.actor] && (frame.argumentAt? .obj).isNone) &&
    (group.predicateFrames?).any (fun frames =>
      match frames with
      | [first,second,third] =>
        group.nativeFrameFor? ``nested.firstScope == some first &&
        group.nativeFrameFor? ``nested.secondScope == some second &&
        group.nativeFrameFor? ``nested.thirdScope == some third &&
        group.nativeFrameFor? ``nested.actions == none &&
        group.nativeFrameFor? ``nested.laterScopes == none &&
        frames.map (·.predicate) == [some nested.first,some nested.second,some nested.third] &&
        frames.all (fun frame => frame.membersAt? .nsubj == some [nested.actor] && (frame.argumentAt? .obj).isNone) &&
        first.modality?.isNone && second.modality? == some .power && third.modality?.isNone &&
        ([first.headSource,second.headSource,third.headSource]).eraseDups.length == 3
      | _ => false)
  | _ => false
end NativeIntransitivePredicateScope



namespace NativeTransparentPredicateScope
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "transparent-predicate-scope" titled "Shared modal scope" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S common source 1 "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.trans.authority"⟩ => { explanation := "Overt common subject." }
    | VERB as frames
      | AUX "must" .aux => model modality : NKind := .duty => { explanation := "One actual auxiliary governs both actions." }
      | VERB
        | VERB
          | VERB "inspect" => model inspect : ObjectId := ⟨"fixture.trans.inspect"⟩ => { explanation := "First action." }
          | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.trans.records"⟩ => { explanation := "First local object." }
        | CCONJ "and"
        | VERB .conj
          | VERB "publish" => model publish : ObjectId := ⟨"fixture.trans.publish"⟩ => { explanation := "Second action." }
          | NOUN "notices" .obj => model notices : ObjectId := ⟨"fixture.trans.notices"⟩ => { explanation := "Second local object." }
    | PUNCT "."

private def transparentValid (frames : List SourcePredicateFrame) : Bool :=
  match frames with
  | [a,b] =>
    a.predicate == some common.inspect && b.predicate == some common.publish &&
      a.membersAt? .obj == some [common.records] && b.membersAt? .obj == some [common.notices] &&
      a.headSource != b.headSource &&
      (a.argumentAt? .obj).map (·.source) != (b.argumentAt? .obj).map (·.source) &&
      [a,b].all (fun f => f.modality? == some .duty &&
        f.membersAt? .nsubj == some [common.authority]) &&
      a.modalityBinding? == b.modalityBinding?
  | _ => false

#guard transparentValid common.frames
#guard [Edition.enactedinitial, Edition.amendedlater].all fun edition =>
  (common.frames.queryAt edition).any fun q => transparentValid q.value

private def probe (actor : ObjectId) (first second : FactStatus) : PredicateMemberCase :=
  ⟨actor, .dependency .obj, fun frame member =>
    if frame.predicate == some common.inspect && member.value == some common.records then first
    else if frame.predicate == some common.publish && member.value == some common.notices then second
    else .undetermined, some .established⟩

#guard [FactStatus.established,.negated,.undetermined].all fun first =>
  [FactStatus.established,.negated,.undetermined].all fun second =>
    (common.frames.query.evaluate (probe common.authority first second)).toOption.any fun rows =>
      rows.map (fun (frame,members) => (frame.predicate,members.map (·.status))) ==
      [(some common.inspect,[first]), (some common.publish,[second])]
#guard (common.frames.query.evaluate (probe ⟨"fixture.trans.wrong"⟩ .established .established)).toOption.any fun rows =>
  rows.length == 2 && rows.all (fun (_,members) => members.map (·.status) == [.negated])

-- Identical printed text is not an excuse to cross a complement boundary
-- or to borrow an incorrectly attached auxiliary from an enclosing scope.
#guard [false,true].all fun changeRole =>
  let q := common.frames.query
  let changed : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if changeRole && label.cat.fields.contains ``common.modality then node.withDependency .advmod
    else if !changeRole && label.cat.linguistic == some (.lex .VERB) &&
      children.any (fun child => child.value.cat.dependency == some .conj) then node.withDependency .xcomp
    else node
  q.tree.components.map (·.text) == changed.components.map (·.text) &&
    !(changed.predicateFramesFor? ``common.frames).any transparentValid &&
    ({ q with originCertificate := none, tree := changed }.evaluate
      (probe common.authority .established .established)).toOption.isNone
end NativeTransparentPredicateScope


namespace RetainedTypedRuleEffectScope
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "retained-typed-rule-effect-scope" titled "Retained typed rule scope" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S closed source 1 "1"
    | NOUN .nsubj condition actor
      | NOUN "officers" => model actor : ObjectId := ⟨"fixture.effect.officers"⟩ => { explanation := "Actual condition holder." }
    | VERB as actions model governance := NKind.duty
      | VERB
        | VERB "review" => model review : ObjectId := ⟨"fixture.effect.review"⟩ => { explanation := "First duty." }
        | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.effect.records"⟩ => { explanation := "First target." }
      | PUNCT ","
      | VERB .conj
        | VERB "publish" => model publish : ObjectId := ⟨"fixture.effect.publish"⟩ => { explanation := "Second duty." }
        | NOUN "notices" .obj => model notices : ObjectId := ⟨"fixture.effect.notices"⟩ => { explanation := "Second target." }
      | PUNCT ","
      | VERB .conj
        | VERB "avoid" => model purpose : NKind := .purpose => { explanation := "Local purpose, not an inferred duty." }
        | NOUN "delay" .obj => model delay : ObjectId := ⟨"fixture.effect.delay"⟩ => { explanation := "Purpose target." }
  | S dependent source 1 "2"
    | NOUN .nsubj condition actor
      | NOUN "officers" => model actor := closed.actor => { explanation := "Same condition holder." }
    | VERB as actions model governance : NKind := (if choice == closed.records then .duty else .right)
      | VERB
        | VERB "review" => model review := closed.review => { explanation := "Actual action." }
        | NOUN "records" .obj => model choice := closed.records => { explanation := "Actual local dependent value." }
      | PUNCT ","
      | VERB .conj
        | VERB "publish" => model publish := closed.publish => { explanation := "Other actual action." }
        | NOUN "notices" .obj => model notices := closed.notices => { explanation := "Other target." }

private def kind (frame : SourcePredicateFrame) : Option NKind :=
  frame.modality?.orElse (fun _ => match frame.scopedModalities with
    | [binding] => some binding.value
    | _ => none)

#guard fixture.retainedEditions.all fun edition =>
  let selected := fixture.nativeSourcesAt edition
  (selected[0]?).any (fun source =>
    source.predicateFrames?.any fun frames =>
      frames.map kind == [some .duty,some .duty,some .purpose] &&
      (source.tree.fieldOccurrence? ``closed.governance).any fun (path, _) =>
        (frames.take 2).all fun frame =>
          frame.scopedModalities.any (fun binding =>
            binding.source == path && binding.declaration == ``closed.governance && binding.value == .duty)) &&
  (selected[1]?).any (fun source =>
    source.predicateFrames?.any fun frames =>
      !frames.isEmpty && frames.all (fun frame => frame.scopedModalities.isEmpty))

-- Changing only the actual role of the governing phrase is not permission
-- to promote its scoped modality into unrelated predicates.
#guard (fixture.nativeSourcesAt .amendedlater).any fun source =>
  (source.tree.fieldOccurrence? ``closed.governance).any fun (owner, _) =>
    let changed : ClauseTree ReviewTypeBinding := source.tree.fold fun label children =>
      let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
      if label.cat.fields.contains ``closed.governance then node.withDependency .advmod else node
    source.tree.components.map (·.text) == changed.components.map (·.text) &&
      !((({source with originCertificate := none, tree := changed}).predicateFrames?).any fun (frames : List SourcePredicateFrame) =>
        frames.any fun frame => frame.scopedModalities.any (fun binding => binding.source == owner))
end RetainedTypedRuleEffectScope

namespace NativeMixedStructuralRules
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel

edition_family for registered "native-mixed-structural-rules" titled "Mixed structural and conditional predicates" where
  enacted ("initial",20260101)
  amended ("later",20270101)

formalized_article fixture retained_from .enactedinitial where
  | S policy source 1 "1"
    | NOUN .nsubj condition actor
      | NOUN "authority" => model actor : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Shared observed subject." }
    | VERB
      | VERB as proposal
        | VERB "encourages" => model encourage : NKind := .other => { explanation := "Non-mandatory recommendation." }
        | NOUN "competition" .obj => model competition : ObjectId := ⟨"fixture.competition"⟩ => { explanation := "First target." }
      | CCONJ "and"
      | VERB .conj model awards := policy.reward
        | VERB "rewards" => model reward : NKind := .other => { explanation := "Independent reward." }
        | NOUN .obj .any as recipients condition
          | NOUN "workers" => model workers : ObjectId := ⟨"fixture.workers"⟩ => { explanation := "First eligible target." }
          | CCONJ "or"
          | NOUN "volunteers" .conj => model volunteers : ObjectId := ⟨"fixture.volunteers"⟩ => { explanation := "Second eligible target." }

#guard policy.proposal.subjectBinding?.bind (·.value) == some policy.actor
#guard policy.proposal.modality? == some .other && policy.proposal.membersAt? .obj == some [policy.competition]
#guard [FactStatus.established,.negated,.undetermined].all fun subject =>
  [FactStatus.established,.negated,.undetermined].all fun target =>
    policy.awards.activeStatus (.established,fun who => if who == policy.actor then subject else .undetermined,
      fun key => if key == policy.workers then target else .negated) == subject.and target

private def observation (status : FactStatus) : NativePredicateObservationCase :=
  { party := .observed (fun frame => if frame.subjectBinding?.bind (·.value) == some policy.actor then status else .undetermined)
    scope := .established
    context := fun _ _ _ => .established
    performed := fun _ _ => .established
    qualification := fun _ _ _ => .established }

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (fixture.nativeSourcesAt edition).any fun source =>
    (source.nativeFrameFor? ``policy.proposal).any fun proposal =>
      [FactStatus.established,.negated,.undetermined].all fun status =>
        (source.predicateObservations (observation status)).toOption.any fun reports =>
          (reports.filter (fun report => report.frame.headSource == proposal.headSource)).any fun report =>
            report.applicability == status && report.targets.map (·.target.head) == [policy.competition]

#guard (fixture.nativeSourcesAt .amendedlater).any fun source =>
  let changed : ClauseTree ReviewTypeBinding := source.tree.fold fun label children =>
    let row : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``policy.proposal then row.withDependency .obj else row
  source.tree.components.map (·.text) == changed.components.map (·.text) &&
    ((({source with tree := changed, originCertificate := none}).nativeFrameFor? ``policy.proposal).isNone)

end NativeMixedStructuralRules

namespace NativeRetainedUnnumberedPredicate
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "native-retained-unnumbered-predicate" titled "One version-selected predicate source" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial source 1 where
  | S variant source "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.retained.actor"⟩ => { explanation := "Actual authority." }
    | VERB as frame
      | AUX "must" .aux => model norm : NKind := .duty => { explanation := "Actual effect." }
      | VERB "assess" => model assess : ObjectId := ⟨"fixture.retained.assess"⟩ => { explanation := "Actual head." }
      | NOUN .obj
        | NOUN "records" => model records : ObjectId := ⟨"fixture.retained.records"⟩ => { explanation := "Both editions." }
        | CCONJ "and" retained_from .amendedlater
        | NOUN "notices" .conj retained_from .amendedlater =>
            model notices : ObjectId := ⟨"fixture.retained.notices"⟩ => { explanation := "Actual amendment." }
    | PUNCT "."

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  let expected := if edition == .amendedlater then [variant.records,variant.notices] else [variant.records]
  (variant.frame.queryAt edition).any (fun q =>
    q.value.predicate == some variant.assess && q.value.modality? == some .duty &&
    q.value.membersAt? .nsubj == some [variant.authority] &&
    q.value.membersAt? .obj == some expected) &&
  (fixture.nativeSourcesAt edition).any (fun source =>
    (source.nativeFrameFor? ``variant.assess).any (fun frame => frame.membersAt? .obj == some expected))

#guard
  let initial := (variant.retainedSyntax .enactedinitial).join
  let later := (variant.retainedSyntax .amendedlater).join
  match initial,later with
  | some a,some b =>
    a.components.map (·.text) != b.components.map (·.text) &&
    (variant.retainedSource.evaluate .enactedinitial a).isSome &&
    (variant.retainedSource.evaluate .amendedlater b).isSome &&
    (variant.retainedSource.evaluate .enactedinitial b).isNone &&
    (variant.retainedSource.evaluate .amendedlater a).isNone
  | _,_ => false
end NativeRetainedUnnumberedPredicate

namespace NativeRetainedNormativeAlternatives
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-retained-normative-alternatives" titled "Native retained normative alternatives" where
  enacted ("initial",20260101)
  amended ("later",20270101)

formalized_article fixture retained_from .enactedinitial where
  | S selected source 1 "1"
    model right
    | NOUN .nsubj through .enactedinitial condition applicants
      | NOUN "Applicants " => model applicants : ObjectId := ⟨"fixture.applicants"⟩ => { explanation := "Initial actual subject." }
    | NOUN .nsubj retained_from .amendedlater condition members
      | NOUN "Members " => model members : ObjectId := ⟨"fixture.members"⟩ => { explanation := "Later actual subject." }
    | VERB through .enactedinitial
      | VERB "have " => model ascription : NormativeAscription := .ascribes => { explanation := "The initial right is nominally ascribed." }
      | NOUN .obj
        | NOUN "a right " => model nominalRight : NKind := .right => { explanation := "Actual right." }
        | VERB .adjunction .acl
          | PART "to " .mark
          | VERB "inspect " => model inspect : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual content." }
          | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.records"⟩ => { explanation := "Actual target." }
    | VERB retained_from .amendedlater
      | AUX "may " .aux => model directRight : NKind := .right => { explanation := "Later right expressed by an auxiliary." }
      | VERB "inspect " => model action := selected.inspect => { explanation := "Same content in a different actual occurrence." }
      | NOUN "records" .obj => model target := selected.records => { explanation := "Same target." }
    | PUNCT "."

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  let holder := if edition == .enactedinitial then selected.applicants else selected.members
  (selected.right.queryAt edition).any fun query =>
    query.value.effect.governing.subjectBinding?.bind (·.value) == some holder &&
    query.value.effect.positions.map (·.modality.value) == [.right] &&
    query.value.effect.positions.all (fun position => position.contents.all (fun frame =>
      frame.predicate == some selected.inspect && frame.membersAt? .obj == some [selected.records])) &&
    [FactStatus.established,.negated,.undetermined].all fun status =>
      (query.validatedNormativeFrame .established (⟨fun condition =>
        if condition.role == .nsubj && condition.binding.value == holder then status else .undetermined⟩ : SourceConditionEvidence)).toOption.any (fun (actual,_) => actual == status)

-- Same edition, same printed text, wrong role of the actual subject.
#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (selected.right.queryAt edition).any fun query =>
    let changed : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
      let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
      if label.cat.dependency == some .nsubj then node.withDependency .obj else node
    query.tree.components.map (·.text) == changed.components.map (·.text) &&
    (({query with tree := changed, originCertificate := none}).validatedNormativeFrame .established
      (⟨fun _ => .established⟩ : SourceConditionEvidence)).toOption.isNone

-- At one actual nominal source, a named legal position can carry both its
-- independent stable identity and its normative modality. The generated
-- normative projection retains the identity, not an extra authored model.
formalized_article namedPositions retained_from .enactedinitial where
  | S positions source 4 "1"
    | NOUN "Holder " .nsubj => model holder : ObjectId := ⟨"fixture.position.holder"⟩ => { explanation := "Actual holder." }
    | VERB as governingFrame
      | VERB "has " => model ascription : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
      | NOUN .obj
        | NOUN
          | NOUN "right " => model right : NamedNormativePosition :=
              { identity := ⟨"fixture.position.right"⟩, kind := .right } => { explanation := "A named right." }
          | VERB .adjunction .acl
            | PART "to " .mark
            | VERB "inspect " => model inspect : ObjectId := ⟨"fixture.position.inspect"⟩ => { explanation := "Actual right content." }
            | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.position.records"⟩ => { explanation := "Actual object." }
        | PUNCT ", "
        | NOUN .conj
          | NOUN "duty " => model duty : NamedNormativePosition :=
              { identity := ⟨"fixture.position.duty"⟩, kind := .duty } => { explanation := "An independent named duty." }
          | VERB .adjunction .acl
            | PART "to " .mark
            | VERB "preserve " => model preserve : ObjectId := ⟨"fixture.position.preserve"⟩ => { explanation := "Actual duty content." }
            | NOUN "records" .obj => model preserved := positions.records => { explanation := "Actual object." }
        | CCONJ " and "
        | NOUN .conj
          | NOUN "power " => model authority : NamedNormativePosition :=
              { identity := ⟨"fixture.position.power"⟩, kind := .power } => { explanation := "An independent named power." }
          | VERB .adjunction .acl
            | PART "to " .mark
            | VERB "decide " => model decide : ObjectId := ⟨"fixture.position.decide"⟩ => { explanation := "Actual power content." }
            | NOUN "matters" .obj => model matters : ObjectId := ⟨"fixture.position.matters"⟩ => { explanation := "Actual object." }

#guard (positions.syntax.normativeFrameFor? ``positions.governingFrame).any fun norm =>
  norm.positions.map (·.modality.value) == [.right,.duty,.power] &&
  norm.positions.map (·.modality.referent) ==
    [some (.object positions.right.identity), some (.object positions.duty.identity),
     some (.object positions.authority.identity)] &&
  norm.positions.map (fun position => position.contents.map (·.predicate)) ==
    [[some positions.inspect],[some positions.preserve],[some positions.decide]]
-- Removing the typed normative meaning leaves the real legal identity
-- and text, but cannot create a normative position from an ObjectId.
#guard
  let bad : ClauseTree ReviewTypeBinding := positions.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``positions.right then
      node.annotate (fun category => { category with payloads := category.payloads.map fun payload =>
        if payload.declaration == (some ``positions.right) then {payload with meaning := none} else payload })
    else node
  positions.syntax.components.map (·.text) == bad.components.map (·.text) &&
    (bad.fieldOccurrence? ``positions.right).any (fun (_, node) =>
      node.value.cat.objectBindings.any (fun (_, id) => id == positions.right.identity)) &&
    (bad.normativeFrameFor? ``positions.governingFrame).isNone

-- A direct auxiliary and nominal ascription competing in the same
-- selected edition are not two mutually exclusive historical readings.
formalized_article conflict retained_from .enactedinitial where
  | S conflicting source 1 "2"
    model right
    | NOUN .nsubj condition holder
      | NOUN "Applicants " => model holder := selected.applicants => { explanation := "Actual subject." }
    | VERB
      | AUX "may " .aux through .enactedinitial => model modality : NKind := .right => { explanation := "Conflicting direct effect." }
      | VERB "have " => model ascription : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
      | NOUN .obj
        | NOUN "a right " => model nominalRight : NKind := .right => { explanation := "Ascribed right." }
        | VERB .adjunction .acl
          | PART "to " .mark
          | VERB "inspect " => model inspect := selected.inspect => { explanation := "Actual content." }
          | NOUN "records" .obj => model records := selected.records => { explanation := "Actual target." }
    | PUNCT "."

#guard (conflicting.right.queryAt .enactedinitial).isNone
#guard (conflicting.right.queryAt .amendedlater).isSome

-- A prohibition of coercion must not be transformed into a prohibition
-- of the complementary subject's choice. The same grammar also supports
-- a true modal head (no independent event), whose complement is its scope.
formalized_article complementBoundary retained_from .enactedinitial where
  | S independentEvent source 3 "1"
    | NOUN "Authority " .nsubj => model authority : ObjectId := ⟨"fixture.scope.authority"⟩ => { explanation := "Governing participant." }
    | VERB as governingFrame
      | AUX "must not " .aux => model ban : NKind := .prohibition => { explanation := "Prohibition of the governing act." }
      | VERB "force " => model force : ObjectId := ⟨"fixture.scope.force"⟩ => { explanation := "Independent governing action." }
      | S .ccomp
        | NOUN "citizen " .nsubj => model citizen : ObjectId := ⟨"fixture.scope.citizen"⟩ => { explanation := "Independent complementary participant." }
        | VERB
          | VERB "choose " => model choose : ObjectId := ⟨"fixture.scope.choose"⟩ => { explanation := "Subordinate choice, not the governing prohibition." }
          | NOUN "belief" .obj => model belief : ObjectId := ⟨"fixture.scope.belief"⟩ => { explanation := "Choice object." }
  | S operatorHead source 3 "2"
    | NOUN "Authority " .nsubj => model authority := independentEvent.authority => { explanation := "Governing participant." }
    | VERB as governingFrame
      | VERB "permits " => model permit : NKind := .permission => { explanation := "Here the actual lexical head denotes the permission, not an independent event." }
      | S .ccomp
        | NOUN "citizen " .nsubj => model citizen := independentEvent.citizen => { explanation := "Holder of the permitted conduct." }
        | VERB
          | VERB "choose " => model choose := independentEvent.choose => { explanation := "Actual permitted content." }
          | NOUN "belief" .obj => model belief := independentEvent.belief => { explanation := "Actual choice object." }

#guard (independentEvent.syntax.normativeFrameFor? ``independentEvent.governingFrame).any fun norm =>
  norm.positions.map (·.modality.value) == [.prohibition] &&
  (norm.positions.flatMap (·.contents)).map (·.predicate) == [some independentEvent.force] &&
  norm.governing.subjectBinding?.bind (·.value) == some independentEvent.authority &&
  (norm.governing.clauseAt? .ccomp).any (fun path =>
    (independentEvent.syntax.predicateExtentFrames? path false).any fun frames =>
      frames.map (·.predicate) == [some independentEvent.choose] &&
      frames.all (fun frame => frame.subjectBinding?.bind (·.value) == some independentEvent.citizen))
#guard (operatorHead.syntax.normativeFrameFor? ``operatorHead.governingFrame).any fun norm =>
  norm.positions.map (·.modality.value) == [.permission] &&
  (norm.positions.flatMap (·.contents)).map (·.predicate) == [some operatorHead.choose] &&
  (norm.positions.flatMap (·.contents)).all (fun frame =>
    frame.subjectBinding?.bind (·.value) == some operatorHead.citizen)
-- Exact retained text does not justify changing the actual clause argument
-- into a nominal object or substituting the complementary actor.
#guard
  let bad : ClauseTree ReviewTypeBinding := independentEvent.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .ccomp then node.withDependency .obj else node
  independentEvent.syntax.components.map (·.text) == bad.components.map (·.text) &&
    (bad.normativeFrameFor? ``independentEvent.governingFrame).isNone

end NativeRetainedNormativeAlternatives
