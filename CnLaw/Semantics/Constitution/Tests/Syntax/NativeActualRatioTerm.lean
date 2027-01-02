-- @audit-tag nativeactualratioterm
import CnLaw.Kernel.Syntax.Tree.Collective
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace ActualRatioSources.Term
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax.Static CnLaw.VotingThreshold
open CnLaw.Semantics.Constitution

private def check (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [GeneralPrinciple.article1,
    GeneralPrinciple.article2,
    CongressStatus.article57,
    CongressTerm.article60]).toOption
  let s ← (db.atEdition (CongressTerm.article60.key `exceptional) e).toOption
  let frame := (← (query s `exceptional.voteFrame).toOption).cursor
  let .ballot actor vote ← frame.countSyntax.toOption | none
  let [den,division,num,cmp] := vote.threshold.operands | none
  guard (frame.head.map (·.id) == some (← (query s `exceptional.approve).toOption).id &&
    (← actor.objectId.toOption) == ⟨"cn-npcsc"⟩ &&
    (← vote.base.nominalHead.toOption).id == (← (query s `exceptional.members).toOption).id &&
    vote.population == .eligible .totalEligible && vote.threshold.value == atLeastTwoThirds &&
    den.id < division.id && division.id < num.id && num.id < cmp.id)
  return vote.approvalStatus ⟨12,0,12,8⟩ == .established &&
    vote.approvalStatus ⟨12,0,12,7⟩ == .negated &&
    vote.approvalStatus ⟨0,0,0,0⟩ == .undetermined &&
    vote.approvalStatus ⟨13,1,12,8⟩ == .undetermined
#guard HistoricalCorpus.supportedEditions.all fun e => check e == some true

end ActualRatioSources.Term
