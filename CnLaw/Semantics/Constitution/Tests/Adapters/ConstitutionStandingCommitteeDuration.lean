-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Semantics.Constitution.Tests.Semantics.TenureEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«066-StandingCommitteeDuration»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»
import CnLawNational.N.Constitution.S001.Part002

namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStandingCommitteeDuration

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static CnLawNormVerify CnLawNormVerify.ArticleAlignment
open GeneralPrinciple EthnicRelations CongressStatus CongressTerm StandingCommitteeComposition
  StandingCommitteeDuration ProposalRights

private def inputs := [article1,article2,article3,article4,article57,article60,article65,article72,article66]
private def procedureAnchors : List Lean.Name := [`duration.comparison,`duration.completion]

private def procedureNorm {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (root : Cursor s) (kind : NKind) : Option Norm := do
  guard (kind == .procedure)
  comparisonCompletionNorm root procedureAnchors

private def limitNorm {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (root : Cursor s) (kind : NKind) : Option Norm := do
  let frame := (← (query s `consecutiveTenure.limitFrame).toOption).cursor
  let limit ← frame.memberBound.toOption
  guard (limit.kind == .prohibition && limit.op == .gt &&
    limit.limit.amount == 2 && limit.limit.scale == .count &&
    enumerationAgrees limit.participants
      [⟨"cn.office.npcscChair"⟩,⟨"cn.office.npcscViceChair"⟩] &&
    TenureEvidence.samples limit [⟨"cn.office.npcscOrdinaryMember"⟩])
  memberBoundNorm root frame kind

def durationReview : CheckedSentence.Binding Edition :=
  ⟨article66,reviewed2018 inputs article66 `duration procedureAnchors .procedure
    procedureNorm (.enumeration .procedure)⟩

def limitReview : CheckedSentence.Binding Edition :=
  ⟨article66,reviewed2018 inputs article66 `consecutiveTenure [`consecutiveTenure.force] .prohibition
    limitNorm (.enumeration .prohibition)⟩

-- Structural certification is not permission to ignore missing/duplicated
-- declared effects or to substitute a different extracted legal kind.
#guard durationReview.describe.isSome
#guard limitReview.describe.isSome
#guard !({ durationReview with review := {durationReview.review with effects := []} }).describe.isSome
#guard !({ durationReview with review := {durationReview.review with
  effects := [`duration.comparison,`duration.comparison]} }).describe.isSome
#guard !({ durationReview with review := {durationReview.review with
  effects := [`duration.completion,`duration.comparison]} }).describe.isSome
#guard !({ durationReview with review := {durationReview.review with kind := .power} }).describe.isSome
#guard !({ durationReview with review := {durationReview.review with scope := .enumeration .power} }).describe.isSome
#guard !({ durationReview with review := {durationReview.review with
  project := fun root _ => some { kind := .procedure, who := "", what := "", quote := root.spelling }} }).describe.isSome
#guard !({ limitReview with review := {limitReview.review with effects := []} }).describe.isSome

open CnLawNational.N.Constitution.S001 in
private def snapshot : Snapshot :=
  { law := "cn_01_001", edition := "2018-03-11", items := [i_146,i_147] }

#guard (fun results : List Bool => !results.isEmpty && results.all id)
  (CheckedSentence.regressions durationReview snapshot)
#guard (fun results : List Bool => !results.isEmpty && results.all id)
  (CheckedSentence.regressions limitReview snapshot)
/-- Keep the independent scalar behavior regression distinct from the
enumerated/source projection. The authoritative actual record must agree
before the selected comparison or completion consumes synthetic case facts. -/
def durationBehaviorRegressions (binding : CheckedSentence.Binding Edition)
    (snapshot : Snapshot) : List Bool := Id.run do
  let .ok _ := binding.review.check binding.article | return [false]
  let .ok selected := select binding.review.registry binding.review.site.identity
    (.unique binding.review.edition binding.review.reference) | return [false]
  let .ok frame := query selected `duration.comparison | return [false]
  let .ok comparison := frame.cursor.measureComparison | return [false]
  let .ok endpoint := query selected `duration.completion | return [false]
  let .ok completion := endpoint.cursor.completion | return [false]
  let event : ObjectId := ⟨"fixture.event"⟩
  let incumbent : ObjectId := ⟨"fixture.incumbent"⟩
  let actor : ObjectId := ⟨"fixture.actor"⟩
  let successor : ObjectId := ⟨"fixture.successor"⟩
  let key := completion.demand event incumbent actor successor
  return [
    CheckedSentence.verdict binding snapshot == .agrees,
    [FactStatus.established,.negated,.undetermined].all (fun status =>
      [(5,5),(5,6),(6,6)].all fun (a,b) =>
        comparison.operation.test a b == (a == b) &&
        completion.continues event incumbent actor successor [(key,status)] == status.not),
    completion.continues event incumbent actor successor [] == .undetermined,
    CheckedSentence.verdict binding
      {snapshot with items := snapshot.items.map fun item => {item with rules := item.rules.map fun row =>
        {row with what := row.what.replace "选出新的常务委员会为止" "届满为止"}}} == .differs,
    CheckedSentence.verdict binding {snapshot with edition := "wrong-edition"} == .unavailable,
    CheckedSentence.verdict binding {snapshot with items := []} == .unavailable]

#guard (fun results : List Bool => !results.isEmpty && results.all id)
  (durationBehaviorRegressions durationReview snapshot)
#guard CheckedSentence.verdict limitReview
    {snapshot with items := snapshot.items.map fun item => {item with rules := item.rules.map fun row =>
      {row with who := row.who.replace "、副委员长" ""}}} == .differs

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStandingCommitteeDuration
