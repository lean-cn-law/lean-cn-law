import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace PredicativeNominalConduct
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "predicative-nominal-conduct" titled "Independent conduct and qualification" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S norms source 1 "1"
    | NOUN .nsubj
      | ADJ "licensed" .amod => model licensed : ObjectId := ⟨"fixture.licensed"⟩ => { explanation := "Independent holder qualification." }
      | NOUN "operator" => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Actual holder category." }
    | VERB
      | VERB as required
        | VERB "has" => model ascription : NormativeAscription := .ascribes => { explanation := "Ascription." }
        | NOUN .obj
          | NOUN "duty" => model dutyKind : NKind := .duty => { explanation := "Norm kind." }
          | VERB .adjunction .acl
            | VERB "safeguard" => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Required action." }
            | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.records"⟩ => { explanation := "Actual object." }
      | PUNCT ";"
      | VERB .conj as forbidden
        | AUX "must not" .aux => model banKind : NKind := .prohibition => { explanation := "Independent prohibition." }
        | VERB "engage", { explanation := "Grammatical conduct carrier." }
        | NOUN .obj
          | NOUN "conduct" => model conductContent : PredicativeNominalContent := .conduct => { explanation := "Its actual predicate is the prohibited conduct." }
          | VERB .adjunction .acl
            | VERB "disclose" => model disclose : ObjectId := ⟨"fixture.disclose"⟩ => { explanation := "Independent conduct." }
            | NOUN "records" .obj => model sameRecords := norms.records => { explanation := "Same legal object, different occurrence." }
      | PUNCT ";"
      | VERB .conj as ordinary
        | VERB "preserve" => model ordinaryDuty : NKind := .duty => { explanation := "Duty to preserve the object." }
        | NOUN .obj
          | NOUN "documents" => model documents : ObjectId := ⟨"fixture.documents"⟩ => { explanation := "Actual ordinary object." }
          | VERB .adjunction .acl
            | VERB "containing" => model containsRecords : ObjectId := ⟨"fixture.containsRecords"⟩ => { explanation := "Ordinary qualification, not required conduct." }
            | NOUN "records" .obj => model containedRecords := norms.records => { explanation := "Contained object." }

private def person : ObjectId := ⟨"fixture.person"⟩
private def facts (holder positive negative : FactStatus) : NormativeMemberCase QualifiedNominalEvidence :=
  ⟨.established, ⟨person,fun _ _ => .undetermined,
    fun p a q => if p == person && a == norms.actor && q == norms.licensed then holder else .undetermined⟩,
   .dependency .obj, fun modality frame member =>
     if member.value != some norms.records then .undetermined
     else if modality.value == .duty && frame.predicate == some norms.protect then positive
     else if modality.value == .prohibition && frame.predicate == some norms.disclose then negative
     else .undetermined⟩

#guard (norms.syntax.normativeFrameFor? ``norms.ordinary).any (fun norm =>
  norm.positions.map (·.modality.value) == [.duty] &&
  norm.positions.all (fun pos => pos.contents.map (·.source) == [norm.governing.source]) &&
  norm.qualifyingPredications.any (fun q => q.predicate.predicate == some norms.containsRecords))

#guard [FactStatus.established,.negated,.undetermined].all fun h =>
  [FactStatus.established,.negated,.undetermined].all fun a =>
  [FactStatus.established,.negated,.undetermined].all fun b =>
    (norms.required.query.evaluate (facts h a b)).toOption.any (fun (status, positions) =>
      status == h && positions.map (fun (kind, contents) => (kind,contents.flatten.map (·.status))) == [(.duty,[a])]) &&
    (norms.forbidden.query.evaluate (facts h a b)).toOption.any (fun (status, positions) =>
      status == h && positions.map (fun (kind, contents) => (kind,contents.flatten.map (·.status))) == [(.prohibition,[b])])

-- Mutating only the semantic marker must not retain a stale query.
#guard
  let original := norms.syntax
  let key : Lean.Name := ``norms.conductContent
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let updated := if label.cat.fields.contains key then
      match label with
      | .terminal cat tok => .terminal { cat with payloads := cat.payloads.map fun payload =>
          if payload.declaration == (some key) then { payload with meaning := none } else payload } tok
      | _ => label
    else label
    RoseTree.node updated children
  original.components.map (·.text) == changed.components.map (·.text) &&
    (({ norms.forbidden.query with originCertificate := none, tree := changed }).evaluate (facts .established .established .negated)).toOption.isNone

-- A wrong source occurrence / relation cannot borrow the other normative content.
#guard
  let original := norms.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``norms.disclose then node.withDependency .obj else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (({ norms.forbidden.query with originCertificate := none, tree := changed }).evaluate (facts .established .established .negated)).toOption.isNone
end PredicativeNominalConduct
