import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeExactNumericBounds
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "numeric-bounds" titled "Native legal numerical boundaries" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S limit source 1 "1"
    | NOUN .nsubj
      | NOUN "officer" => model premier : ObjectId := ⟨"fixture.officer"⟩ =>
          { explanation := "One actual office." }
      | PUNCT ",", { explanation := "Coordinates offices under a single bound." }
      | NOUN "deputy" .conj => model vice : ObjectId := ⟨"fixture.deputy"⟩ =>
          { explanation := "One actual office." }
      | PUNCT ",", { explanation := "Coordinates offices under a single bound." }
      | NOUN "member" .conj => model councillor : ObjectId := ⟨"fixture.member"⟩ =>
          { explanation := "One actual office." }
    | VERB as limitFrame
      | VERB .adjunction .advcl
        | ADV "consecutively" .advmod =>
            model consecutive : ObjectId := ⟨"fixture.consecutive"⟩ =>
              { explanation := "Consecutive service only." }
        | VERB "serve" =>
            model holding : ObjectId := ⟨"fixture.holding"⟩ =>
              { explanation := "Count terms served consecutively." }
      | AUX "must not" .aux => model force : NKind := .prohibition => { explanation := "Forbids exceeding two terms." }
      | VERB "exceed" =>
          model exceed : NumericComparison true true := .gt =>
            { explanation := "Two terms does not exceed the bound." }
      | NOUN .obj
        | NUM "two" .nummod => model maximum : Nat := 2 => { explanation := "The stated maximum count." }
        | NOUN "terms" => model termCount : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
            { explanation := "Counts terms of consecutive service." }
    | PUNCT "."

#guard limit.force == .prohibition
#guard [Edition.enactedinitial,Edition.amendedlater].all fun e =>
  (limit.limitFrame.queryAt e).any fun query =>
    (query.value.membersAt? .nsubj).any (·.length == 3) &&
    (query.tree.numericBoundaryFor? query.value .obj).any fun boundary =>
      boundary.operation.value == .gt &&
      boundary.modality.value == .prohibition &&
      boundary.measure.magnitude.value == 2 &&
      boundary.measure.unit.value == .count
private def countingBasis (office : ObjectId) : CnLaw.Semantics.ComparisonConditions.Basis :=
  ⟨office.key,"consecutive-terms"⟩

private def boundFacts (office : ObjectId) (n : Nat) : NumericMemberBoundCase where
  participant := .object office
  caseKey := "test.term"
  sample := ⟨n,.count,countingBasis office,"test.term"⟩
  observeParticipant member := if member.attachments.isEmpty then .established else .undetermined
  observeBasis _ contexts :=
    match contexts with
    | [frame] =>
      if frame.predicate == some limit.holding &&
          (frame.singleBindingAt? .advmod).any (·.value == some limit.consecutive) then
        some (countingBasis office)
      else none
    | _ => none

private def exceeds (facts : NumericMemberBoundCase) : Option Organization.FactStatus :=
  (((limit.limitFrame.query.evaluate facts).toOption).join).map (·.status)

#guard
  let premier : ObjectId := ⟨"fixture.officer"⟩
  let vice : ObjectId := ⟨"fixture.deputy"⟩
  let councillor : ObjectId := ⟨"fixture.member"⟩
  exceeds (boundFacts premier 2) == some .negated &&
    exceeds (boundFacts premier 3) == some .established &&
    exceeds (boundFacts vice 3) == some .established &&
    exceeds (boundFacts councillor 3) == some .established &&
    exceeds (boundFacts ⟨"fixture.other"⟩ 3) == none &&
    exceeds (boundFacts ⟨"fixture.unrelated"⟩ 3) == none

#guard
  let facts := boundFacts ⟨"fixture.officer"⟩ 3
  exceeds ({ facts with sample := { facts.sample with unit := .calendarYear } }) == some .undetermined &&
    exceeds ({ facts with sample := { facts.sample with basis := ⟨"other","nonconsecutive"⟩ } }) == some .undetermined &&
    exceeds ({ facts with sample := { facts.sample with caseKey := "other.case" } }) == some .undetermined &&
    exceeds ({ facts with observeBasis := fun _ _ => none }) == some .undetermined

#guard
  let q := limit.limitFrame.query
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``limit.consecutive then node.withDependency .nmod else node
  q.tree.components.map (·.text) == changed.components.map (·.text) &&
    (match ({ q with originCertificate := none, tree := changed }).evaluate (boundFacts ⟨"fixture.officer"⟩ 3) with
     | .error _ | .ok none => true
     | .ok (some report) => report.status == .undetermined)

-- Independent marked conditions cannot be silently bypassed by a standalone
-- numerical bound even when its arithmetic and text are unchanged.
#guard Id.run do
  let q := limit.limitFrame.query
  let changed := q.tree.withConditionSubject (.operand ``limit.force)
  return q.tree.components.map (·.text) == changed.components.map (·.text) &&
    (q.tree.numericBoundaryFor? q.value .obj).isSome &&
    (changed.numericBoundaryFor? q.value .obj).isNone
end NativeExactNumericBounds
