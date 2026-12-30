-- @audit-tag nativeactualratiovoting
import CnLaw.Kernel.Syntax.Tree.Collective
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«064-CongressVoting»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace ActualRatioSources.Voting
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax.Static CnLaw.VotingThreshold
open CnLaw.Semantics.Constitution

private def check (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [GeneralPrinciple.article1,
    GeneralPrinciple.article2,
    RuleOfLaw.article5,
    CongressStatus.article57,
    CongressComposition.article59,
    CongressVoting.article64]).toOption
  let article := CongressVoting.article64
  let s ← (db.atEdition (article.key `amendment) e).toOption
  let other ← (db.atEdition (article.key `ordinaryMotion) e).toOption
  let frame := (← (query s `amendment.proposalFrame).toOption).cursor
  let proposed ← frame.collective.toOption
  let voteFrame := (← (query s `amendment.adoptionFrame).toOption).cursor
  let ordinary := (← (query other `ordinaryMotion.adoptionFrame).toOption).cursor
  let .ballot _ vote ← voteFrame.countSyntax.toOption | none
  let .ballot _ bill ← ordinary.countSyntax.toOption | none
  let [den,relation,num,cmp] := proposed.threshold.operands | none
  let [d,_,n,_] := vote.threshold.operands | none
  let member : ObjectId := ⟨"cn.constitution.art59.deputy"⟩
  let committee : ObjectId := ⟨"cn-npcsc"⟩
  guard (proposed.route == .alternative committee && proposed.member == member &&
    proposed.action == ⟨"cn.constitution.art64.proposeAmendment"⟩ &&
    proposed.threshold.value == ⟨1,5,.ge⟩ && den.id < relation.id && relation.id < num.id && num.id < cmp.id &&
    vote.threshold.value == atLeastTwoThirds && d.id < n.id && vote.population == .whole &&
    bill.threshold.value == strictHalf && bill.population == .whole &&
    (← (← vote.base.nominalHead.toOption).objectId.toOption) == member &&
    (← (← bill.base.nominalHead.toOption).objectId.toOption) == member &&
    voteFrame.head.map (·.id) == some (← (query s `amendment.adopt).toOption).id &&
    vote.approvalStatus ⟨12,0,12,8⟩ == .established &&
    vote.approvalStatus ⟨12,0,12,7⟩ == .negated &&
    vote.approvalStatus ⟨0,0,0,0⟩ == .undetermined &&
    vote.approvalStatus ⟨13,1,12,8⟩ == .undetermined &&
    bill.approvalStatus ⟨12,0,12,6⟩ == .negated &&
    bill.approvalStatus ⟨12,0,12,7⟩ == .established)
  let matter : ObjectId := ⟨"amendment-proposal"⟩
  let target : ObjectId := ⟨"cn.constitution.art64.revision"⟩
  let count ← proposed.demand matter target
  let institution ← proposed.institutionalDemand matter target
  let assess := fun n d status => proposed.evaluate matter none proposed.action target
    {counts := [(count,n,d)], institutional := status}
  guard (count.member == some member && count.actor != committee && count.population.isNone &&
    institution.actor == committee && institution.member.isNone &&
    assess 1 5 [(institution,.negated)] == .established &&
    assess 1 6 [(institution,.established)] == .established &&
    assess 1 6 [(institution,.negated)] == .negated &&
    assess 1 6 [(institution,.undetermined)] == .undetermined &&
    assess 1 6 [({institution with matter := ⟨"other"⟩},.established)] == .undetermined &&
    assess 1 6 [({institution with occurrence := den.id},.established)] == .undetermined &&
    assess 1 5 [] == .established && assess 1 0 [(institution,.negated)] == .undetermined &&
    assess 6 5 [(institution,.negated)] == .undetermined)
  let wrong := {article with sentences := article.sentences.map fun sentence =>
    {sentence with rows := sentence.rows.map fun row =>
      if row.row.names.contains `amendment.voteRatioTokenRole then
        {row with row := {row.row with grammar := {row.row.grammar with dependency := some .advmod}}}
      else row}}
  let amended ← (HistoricalCorpus.registryFor [wrong]).toOption
  let selected ← (amended.atEdition (wrong.key `amendment) e).toOption
  let changed := (← (query selected `amendment.adoptionFrame).toOption).cursor
  return selected.record.site == s.record.site && changed.countSyntax.toOption.isNone &&
    !(validate s selected.record.site selected.record.tree.rows)

#guard HistoricalCorpus.supportedEditions.all fun e => check e == some true

end ActualRatioSources.Voting
