import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Collective
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeRatioThresholds
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel CnLaw.VotingThreshold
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
  | S proposal source 1 "3"
    | VERB
      | NOUN .nsubj
        | NOUN "Committee" => model committee : ObjectId := ⟨"fixture.committee"⟩ => { explanation := "Independent proposal route." }
        | CCONJ "or" .any
        | NOUN .conj
          | NUM "one" => model numerator : Nat := 1 => { explanation := "Actual numerator." }
          | NOUN .nmod
            | ADP "out of" .case => model relation : RatioTokenRole := .division => { explanation := "Fractional relation." }
            | NUM "five" => model denominator : Nat := 5 => { explanation := "Actual denominator." }
          | ADV "or more" .advmod => model boundary : ThresholdKind := .ge => { explanation := "Includes equality." }
          | ADP .adjunction .nmod
            | ADP "of"
            | NOUN "members" .obl => model members := qualified.members => { explanation := "Proposal population, not committee." }
      | VERB "propose" => model propose : ObjectId := ⟨"fixture.propose"⟩ => { explanation := "An actual proposal. Independent member threshold." }
    | PUNCT "."

private def editions := [Edition.enactedinitial,Edition.amendedlater]
private def councilId : ObjectId := ⟨"fixture.council"⟩
private def approvalId : ObjectId := ⟨"fixture.approve"⟩
private def memberId : ObjectId := ⟨"fixture.members"⟩
private def committeeId : ObjectId := ⟨"fixture.committee"⟩
private def proposalId : ObjectId := ⟨"fixture.propose"⟩
private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (paragraph,path,text) ←
    if key == fixture.key `qualified then some ("1",1,"Councilapprovesbyat leasttwoout ofthreeofallmembers.")
    else if key == fixture.key `fused then some ("2",2,"Councilapprovesbya majorityofallmembers.")
    else if key == fixture.key `proposal then some ("3",3,"Committeeoroneout offiveor moreofmemberspropose.")
    else none
  return ⟨key,⟨"fixture","native-ratio-digest",1,[path]⟩,.paragraph paragraph,
    LawSource.SourceText.inEdition ref 1 paragraph text⟩

private def realRegistry := (registry editionFamily.reference? (fun key ref => do
  let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
  pin key e) pin [fixture]).toOption

private def field {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (name : Lean.Name) : Option (Cursor s) := (query s name).toOption.map (·.cursor)

private def checkQualified (e : Edition) : Option Bool := do
  let db ← realRegistry
  let s ← (db.atEdition (fixture.key `qualified) e).toOption
  let governor ← field s `qualified.approval
  let bound ← (governor.ratioCriterionFor .obl .nmod (.object memberId)).toOption
  let report := bound.criterion
  let [cmp,num,relation,den] := report.threshold.operands | none
  let cmpHit ← field s `qualified.boundary
  let nHit ← field s `qualified.numerator
  let denHit ← field s `qualified.denominator
  let relHit ← field s `qualified.relation
  let marker ← report.populationMarker
  let baseHit ← field s `qualified.base
  let members ← field s `qualified.members
  let approve ← field s `qualified.approve
  let council ← field s `qualified.council
  return report.threshold.value == atLeastTwoThirds && cmp.id == cmpHit.id &&
    num.id == nHit.id && den.id == denHit.id && relation.id == relHit.id &&
    num.id != den.id && den.id != relation.id && num.id < den.id &&
    (← num.binding).meaning == some (.quantityMagnitude 2) &&
    (← den.binding).meaning == some (.quantityMagnitude 3) &&
    (← relation.binding).meaning == some (.ratioRole .division) &&
    (← cmp.binding).meaning == some (.ratioBoundary .ge) &&
    report.population == some (.eligible .totalEligible) && marker.id == baseHit.id &&
    bound.evidence.domain == ⟨members.id,.object memberId⟩ &&
    bound.evidence.predicate == ⟨approve.id,some approvalId⟩ &&
    bound.evidence.actor == some ⟨council.id,.object councilId⟩ &&
    bound.evidence.baseMarker == some (marker.id,.denominatorBase .totalEligible) &&
    s.record.site == (← pin (fixture.key `qualified) e)

#guard editions.all fun e => checkQualified e == some true

private def checkFused (e : Edition) : Option Bool := do
  let db ← realRegistry
  let s ← (db.atEdition (fixture.key `fused) e).toOption
  let governor ← field s `fused.approval
  let bound ← (governor.ratioCriterionFor .obl .nmod (.object memberId)).toOption
  let report := bound.criterion
  let [ratio] := report.threshold.operands | none
  return report.threshold.value == strictHalf &&
    (← ratio.binding).meaning == some (.ratioThreshold strictHalf) &&
    report.population == some (.eligible .totalEligible) &&
    report.populationMarker.map (·.id) == (field s `fused.base).map (·.id)

#guard editions.all fun e => checkFused e == some true

private def checkProposal (e : Edition) : Option Bool := do
  let db ← realRegistry
  let s ← (db.atEdition (fixture.key `proposal) e).toOption
  let predicate ← field s `proposal.propose
  let governor ← predicate.parent?
  let actual ← (governor.ratioCriterionFor .nsubj .nmod (.object memberId)).toOption
  let members ← field s `proposal.members
  let committee ← field s `proposal.committee
  return actual.criterion.threshold.value == { num := 1, den := 5, kind := .ge } &&
    actual.criterion.population.isNone && actual.criterion.populationMarker.isNone &&
    actual.evidence.domain == ⟨members.id,.object memberId⟩ &&
    actual.evidence.predicate == ⟨predicate.id,some proposalId⟩ &&
    committee.id != actual.evidence.domain.occurrence &&
    (governor.ratioCriterionFor .nsubj .nmod (.object committeeId)).toOption.isNone

#guard editions.all fun e => checkProposal e == some true

private def approvalChecks (e : Edition) : Option Bool := do
  let db ← realRegistry
  let a ← (db.atEdition (fixture.key `qualified) e).toOption
  let b ← (db.atEdition (fixture.key `fused) e).toOption
  let x ← ((← field a `qualified.approval).ratioCriterionFor .obl .nmod (.object memberId)).toOption
  let y ← ((← field b `fused.approval).ratioCriterionFor .obl .nmod (.object memberId)).toOption
  let base := Population.eligible .totalEligible
  let assess := fun (yes total : Nat) => x.approvalStatus "approval" base
    [(x.demand "approval",some ⟨total,0,total,yes⟩)]
  let majority := fun (yes total : Nat) => y.approvalStatus "approval" base
    [(y.demand "approval",some ⟨total,0,total,yes⟩)]
  return assess 2 3 == some .established && assess 1 3 == some .negated &&
    assess 4 3 == some .undetermined && assess 0 0 == some .undetermined &&
    majority 2 4 == some .negated && majority 3 4 == some .established

#guard editions.all fun e => approvalChecks e == some true

private def negativeApproval (e : Edition) : Option Bool := do
  let db ← realRegistry
  let s ← (db.atEdition (fixture.key `qualified) e).toOption
  let governor ← field s `qualified.approval
  let report ← (governor.ratioCriterionFor .obl .nmod (.object memberId)).toOption
  let base := Population.eligible .totalEligible
  let key := report.demand "approval"
  let tally : Tally := ⟨3,0,3,2⟩
  let excluded : Tally := ⟨4,1,3,2⟩
  let rows := [(key,some tally)]
  let other ← (db.atEdition (fixture.key `fused) e).toOption
  let foreign ← ((← field other `fused.approval).ratioCriterionFor .obl .nmod (.object memberId)).toOption
  let old ← (db.atEdition (fixture.key `qualified)
    (if e == .enactedinitial then .amendedlater else .enactedinitial)).toOption
  let oldRatio ← ((← field old `qualified.approval).ratioCriterionFor .obl .nmod (.object memberId)).toOption
  let wrongActorEvidence : SourceRatioObservation := {report.evidence with
    actor := report.evidence.actor.map (fun actor => {actor with identity := .object committeeId})}
  let wrongRoleEvidence : SourceRatioObservation := {report.evidence with argumentRole := .obj}
  let wrongBaseEvidence : SourceRatioObservation := {report.evidence with
    baseMarker := report.evidence.baseMarker.map (fun (id,_) => (id,.denominatorBase .presentEligible))}
  let wrongActor := {key with role := .ratioObservation wrongActorEvidence}
  let wrongRole := {key with role := .ratioObservation wrongRoleEvidence}
  let wrongBase := {key with role := .ratioObservation wrongBaseEvidence}
  return report.approvalStatus "approval" (.eligible .presentEligible) rows == none &&
    (governor.ratioCriterionFor .obl .nmod (.object committeeId)).toOption.isNone &&
    report.approvalStatus "approval" base [(key,some excluded)] == some .undetermined &&
    report.approvalStatus "approval" base [(key,none)] == some .undetermined &&
    report.approvalStatus "other.motion" base rows == some .undetermined &&
    report.approvalStatus "approval" base (rows ++ rows) == some .undetermined &&
    report.approvalStatus "approval" base [(wrongActor,some tally)] == some .undetermined &&
    report.approvalStatus "approval" base [(wrongRole,some tally)] == some .undetermined &&
    report.approvalStatus "approval" base [(wrongBase,some tally)] == some .undetermined &&
    report.approvalStatus "approval" base [(foreign.demand "approval",some tally)] == some .undetermined &&
    report.approvalStatus "approval" base [(oldRatio.demand "approval",some tally)] == some .undetermined

#guard editions.all fun e => negativeApproval e == some true

private def proposalCounts (e : Edition) : Option Bool := do
  let db ← realRegistry
  let s ← (db.atEdition (fixture.key `proposal) e).toOption
  let predicate ← field s `proposal.propose
  let governor ← predicate.parent?
  let report ← (governor.ratioCriterionFor .nsubj .nmod (.object memberId)).toOption
  let key := report.demand "proposal"
  let assess := fun n d => report.countStatus "proposal" [(key,n,d)]
  return assess 1 5 == .established && assess 1 6 == .negated &&
    assess 1 0 == .undetermined &&
    report.countStatus "other" [(key,1,5)] == .undetermined

#guard proposalCounts .amendedlater == some true

-- Same legal source and printed words; the edited selected occurrence, not
-- an invalidated stale certificate, must reject the wrong attachments.
private def rejectsEdited (e : Edition) (edit : Nat → Row Label Bindings → Row Label Bindings) :
    Option Bool := do
  let db ← realRegistry
  let key := fixture.key `qualified
  let s ← (db.atEdition key e).toOption
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) => edit i row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text && rows != s.record.tree.rows &&
    !validate s s.record.site rows)
  let replacement : CnLaw.Syntax.Static.Record Label Bindings := ⟨s.record.site,tree⟩
  let alternate (id : ProvisionId) (version : Edition) :
      Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == key && version == e then Except.ok replacement else db.record id version
  let edited : Registry Edition := {db with record := alternate}
  let t ← (edited.atEdition key e).toOption
  let governor ← field t `qualified.approval
  return (governor.ratioCriterionFor .obl .nmod (.object memberId)).toOption.isNone

#guard editions.all fun e => rejectsEdited e (fun _ row =>
  if row.names.contains `qualified.relation then
    {row with grammar := {row.grammar with dependency := some .advmod}} else row) == some true

#guard editions.all fun e => rejectsEdited e (fun _ row =>
  if row.names.contains `qualified.denominator then
    {row with grammar := {row.grammar with dependency := some .advmod}} else row) == some true

-- Repetition changes the material text. Independently certify the mutated
-- selected tree, and require rejection of the competing actual denominator.
private def duplicateDenominator (e : Edition) : Option Bool := do
  let db ← realRegistry
  let key := fixture.key `qualified
  let s ← (db.atEdition key e).toOption
  let relation ← field s `qualified.relation
  let holder ← relation.parent?
  let parent ← holder.parent?
  let rows := s.record.tree.rows
  let duplicate := (rows.drop holder.node.start).take (holder.id-holder.node.start+1)
  let parentRow ← rows[parent.id]?
  let .branch arity := parentRow.shape | none
  let changed := rows.take parent.id ++ duplicate ++
    [{parentRow with shape := .branch (arity+1)}] ++ rows.drop (parent.id+1)
  guard (changed.length > rows.length && !validate s s.record.site changed)
  let some tree := certify changed | return true
  guard (tree.index.text != s.record.tree.index.text)
  let site := {s.record.site with source := {s.record.site.source with quotation := tree.index.text}}
  let replacement : CnLaw.Syntax.Static.Record Label Bindings := ⟨site,tree⟩
  let alternate (id : ProvisionId) (version : Edition) :
      Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == key && version == e then Except.ok replacement else db.record id version
  let edited : Registry Edition := {db with record := alternate}
  let some t := (edited.atEdition key e).toOption | return true
  let some governor := field t `qualified.approval | return true
  return (governor.ratioCriterionFor .obl .nmod (.object memberId)).toOption.isNone

#guard editions.all fun e => duplicateDenominator e == some true

#guard editions.all fun e => rejectsEdited e (fun _ row =>
  let mark := if row.names.contains `qualified.numerator then some 3
    else if row.names.contains `qualified.denominator then some 2 else none
  match mark with
  | none => row
  | some n => {row with value := row.value.map fun bindings => bindings.map fun binding =>
      match binding.meaning with
      | some (.quantityMagnitude _) => {binding with meaning := some (.quantityMagnitude n)}
      | _ => binding}) == some true

end NativeRatioThresholds
