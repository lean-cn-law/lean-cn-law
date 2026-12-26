import CnLaw.Kernel.Syntax.Article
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
