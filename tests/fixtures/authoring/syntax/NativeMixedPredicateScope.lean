import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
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
    | VERB
      | VERB
        | VERB "inspect" => model first : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual verb without this modal." }
        | CCONJ "and"
        | VERB .conj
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

end NativeMixedPredicateScope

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
