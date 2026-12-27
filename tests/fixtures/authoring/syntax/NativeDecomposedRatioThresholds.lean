import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeRatioThresholds
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel CnLaw.VotingThreshold
edition_family for registered "native-ratio-thresholds" titled "Source-aligned ratio and actual population" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S qualified source 1 "1"
    | PROPN "Council" .nsubj => model council : ObjectId := ⟨"fixture.council"⟩ => { explanation := "Actual approving institution." }
    | VERB as approval
      | VERB "approves" => model approve : ObjectId := ⟨"fixture.approve"⟩ => { explanation := "Approval, not proposal." }
      | ADP .adjunction .obl
        | ADP "by"
        | NOUN .obl
          | ADV "at least" .advmod => model boundary : ThresholdKind := .ge => { explanation := "Includes equality." }
          | NUM "two" => model numerator : Nat := 2 => { explanation := "Actual numerator." }
          | NOUN .nmod
            | ADP "out of" .case => model relation : RatioTokenRole := .division => { explanation := "Fractional relation." }
            | NUM "three" => model denominator : Nat := 3 => { explanation := "Actual denominator." }
          | ADP .adjunction .nmod
            | ADP "of"
            | NOUN .obl
              | DET "all" .det => model base : DenominatorBase := .totalEligible => { explanation := "All eligible members." }
              | NOUN "members" => model members : ObjectId := ⟨"fixture.members"⟩ => { explanation := "Actual denominator population." }
    | PUNCT "."
  | S fused source 1 "2"
    | PROPN "Council" .nsubj => model council := qualified.council => { explanation := "Same approving institution." }
    | VERB as approval
      | VERB "approves" => model approve := qualified.approve => { explanation := "Same act, different threshold occurrence." }
      | ADP .adjunction .obl
        | ADP "by"
        | NOUN .obl
          | NUM "a majority" => model ratio : RatioThreshold := strictHalf => { explanation := "Strictly more than half." }
          | ADP .adjunction .nmod
            | ADP "of"
            | NOUN .obl
              | DET "all" .det => model base : DenominatorBase := .totalEligible => { explanation := "All eligible members." }
              | NOUN "members" => model members := qualified.members => { explanation := "Actual denominator population." }
    | PUNCT "."
  | S proposal source 1 "3" ({ conclusion := "Actual proposal.", scopeNote := "Independent member threshold.", value := some propose })
    | VERB
      | NOUN .nsubj
        | NOUN "Committee" => model committee : ObjectId := ⟨"fixture.committee"⟩ => { explanation := "Independent proposal route." }
        | CCONJ "or"
        | NOUN .conj
          | NUM "one" => model numerator : Nat := 1 => { explanation := "Actual numerator." }
          | NOUN .nmod
            | ADP "out of" .case => model relation : RatioTokenRole := .division => { explanation := "Fractional relation." }
            | NUM "five" => model denominator : Nat := 5 => { explanation := "Actual denominator." }
          | ADV "or more" .advmod => model boundary : ThresholdKind := .ge => { explanation := "Includes equality." }
          | ADP .adjunction .nmod
            | ADP "of"
            | NOUN "members" .obl => model members := qualified.members => { explanation := "Proposal population, not committee." }
      | VERB "propose" => model propose : ObjectId := ⟨"fixture.propose"⟩ => { explanation := "An actual proposal." }
    | PUNCT "."

#guard [Edition.enactedinitial,Edition.amendedlater].all fun e =>
  (qualified.approval.queryAt e).any fun q =>
    (q.value.ratioCriterionFor? .obl (some .nmod)).any fun report =>
      report.operand.threshold == atLeastTwoThirds &&
      report.operand.fraction.isNone && report.operand.boundary.isSome &&
      report.operand.numerator.isSome && report.operand.denominator.isSome && report.operand.relation.isSome &&
      report.operand.numerator.map (·.source) != report.operand.denominator.map (·.source) &&
      report.operand.denominator.map (·.source) != report.operand.relation.map (·.source) &&
      report.operand.numerator.any (·.value == 2) && report.operand.denominator.any (·.value == 3) &&
      (match report.operand.numerator,report.operand.denominator with
       | some n, some den =>
         let positions := q.tree.positionedSubtrees.map Prod.fst
         positions.idxOf n.source < positions.idxOf den.source
       | _,_ => false) &&
      report.domain.reference? == some (.object qualified.members) &&
      report.base.any (·.value == .totalEligible)
#guard [Edition.enactedinitial,Edition.amendedlater].all fun e =>
  (fused.approval.queryAt e).any fun q =>
    (q.value.ratioCriterionFor? .obl (some .nmod)).any fun report =>
      report.operand.threshold == strictHalf && report.operand.fraction.isNone &&
      report.operand.boundary.isNone && report.base.any (·.value == .totalEligible)
private def proposalFrameAt (edition : Edition) : Option SourcePredicateFrame := do
  let [source] := (fixture.nativeSourcesAt edition).filter
    (fun source => source.reading.source.provision.paragraph == "3") | none
  let [frame] ← source.predicateFrames? | none
  return frame

#guard [Edition.enactedinitial,Edition.amendedlater].all fun e =>
  (proposalFrameAt e).any fun frame =>
    (frame.ratioForDomain? .nsubj (some .nmod) (.object proposal.members)).any fun report =>
      report.operand.threshold == { num := 1, den := 5, kind := .ge } && report.base.isNone &&
      (frame.ratioForDomain? .nsubj (some .nmod) (.object proposal.committee)).isNone

private def tallyCase (yes total : Nat) : NativeRatioApprovalCase where
  role := .obl
  domainRole := some .nmod
  domain := .object qualified.members
  base := .totalEligible
  caseKey := "approval"
  observe frame criterion :=
    if frame.predicate == some qualified.approve &&
        frame.membersAt? .nsubj == some [qualified.council] &&
        criterion.domain.reference? == some (.object qualified.members)
    then some { caseKey := "approval", total := total, excluded := some 0, present := total, yes := yes }
    else none

#guard qualified.approval.query.evaluate (tallyCase 2 3) == some .established &&
  qualified.approval.query.evaluate (tallyCase 1 3) == some .negated &&
  qualified.approval.query.evaluate (tallyCase 4 3) == some .undetermined &&
  qualified.approval.query.evaluate (tallyCase 0 0) == some .undetermined &&
  fused.approval.query.evaluate (tallyCase 2 4) == some .negated &&
  fused.approval.query.evaluate (tallyCase 3 4) == some .established
#guard
  let facts := tallyCase 2 3
  let excluded : RatioTallySample := {
    caseKey := "approval"
    total := 4
    excluded := some 1
    present := 3
    yes := 2 }
  let unknown := { excluded with total := 3, excluded := none }
  qualified.approval.query.evaluate ({ facts with base := .presentEligible }) == none &&
  qualified.approval.query.evaluate ({ facts with domain := .object proposal.committee }) == none &&
  qualified.approval.query.evaluate ({ facts with observe := fun _ _ => some excluded }) == some .undetermined &&
  qualified.approval.query.evaluate ({ facts with observe := fun _ _ => some unknown }) == some .undetermined &&
  qualified.approval.query.evaluate ({ facts with caseKey := "other.motion" }) == some .undetermined

private def countCase (n total : Nat) : NativeRatioCountCase where
  role := .nsubj
  domainRole := some .nmod
  domain := .object proposal.members
  caseKey := "proposal"
  observe frame criterion :=
    if frame.predicate == some proposal.propose && criterion.domain.reference? == some (.object proposal.members)
    then some ⟨"proposal",n,total⟩ else none

#guard (proposalFrameAt .amendedlater).any fun frame =>
  (countCase 1 5).assess frame == some .established &&
  (countCase 1 6).assess frame == some .negated &&
  (countCase 1 0).assess frame == some .undetermined &&
  ({ (countCase 1 5) with caseKey := "other" }).assess frame == some .undetermined

-- The same original words with an incorrect comparison attachment cannot
-- be treated as a different effective numeric rule.
#guard Id.run do
  let q := qualified.approval.query
  let changed : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``qualified.relation then node.withDependency .advmod else node
  return q.tree.components.map (·.text) == changed.components.map (·.text) &&
    ({ q with tree := changed, originCertificate := none }).evaluate (tallyCase 2 3) == none

private def rejectedRatio (tree : ClauseTree ReviewTypeBinding) : Bool :=
  match tree.predicateFrameFor? (sourceNode qualified.approval.query.name) with
  | none => true
  | some frame => (frame.ratioCriterionFor? .obl (some .nmod)).isNone

#guard Id.run do
  let q := qualified.approval.query
  let missing : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``qualified.denominator then node.withDependency .advmod else node
  return q.tree.components.map (·.text) == missing.components.map (·.text) &&
    rejectedRatio missing

#guard Id.run do
  let q := qualified.approval.query
  let duplicate : ClauseTree ReviewTypeBinding := q.tree.fold fun label (children : List (ClauseTree ReviewTypeBinding)) =>
    let den := children.find? fun child =>
      child.value.cat.dependency == some .nmod &&
        child.positionedSubtrees.any (fun (_,node) => node.value.cat.fields.contains ``qualified.denominator)
    RoseTree.node label (children ++ den.toList)
  return duplicate.components.length > q.tree.components.length && rejectedRatio duplicate

#guard Id.run do
  let q := qualified.approval.query
  let swapped : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    let mark := if label.cat.fields.contains ``qualified.numerator then some 3
      else if label.cat.fields.contains ``qualified.denominator then some 2 else none
    match mark with
    | none => node
    | some value => ClauseTree.annotate (fun cat => { cat with payloads := cat.payloads.map fun binding =>
        match binding.meaning with
        | some (.quantityMagnitude _) => { binding with meaning := some (.quantityMagnitude value) }
        | _ => binding }) node
  return q.tree.components.map (·.text) == swapped.components.map (·.text) &&
    rejectedRatio swapped

end NativeRatioThresholds
