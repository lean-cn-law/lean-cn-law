-- @audit-tag nativeactualratiosessions
import CnLaw.Kernel.Syntax.Tree.Collective
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace ActualRatioSources.Sessions
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax.Static CnLaw.VotingThreshold
open CnLaw.Semantics.Constitution

private def check (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [GeneralPrinciple.article1,
    GeneralPrinciple.article2,
    CongressComposition.article59,
    CongressSessions.article61]).toOption
  let s ← (db.atEdition (CongressSessions.article61.key `extraordinary) e).toOption
  let proposal := (← (query s `extraordinary.proposal).toOption).cursor
  let clause ← proposal.parent?
  let subject ← clause.role .nsubj
  let head ← subject.nominalHead.toOption
  let ratio ← subject.threshold.toOption
  let [den,division,num,cmp] := ratio.operands | none
  guard (proposal.identity == some ⟨"cn.constitution.art61.proposal"⟩ &&
    head.id == (← (query s `extraordinary.deputy).toOption).id &&
    (← head.objectId.toOption) == ⟨"cn.constitution.art59.deputy"⟩ &&
    ratio.value == ⟨1,5,.ge⟩ && den.id < division.id && division.id < num.id && num.id < cmp.id)
  return (subject.vote).toOption.isNone &&
    (ratio.evaluate (some 1) (some 5)).toOption.getD .undetermined == .established &&
    (ratio.evaluate (some 1) (some 6)).toOption.getD .undetermined == .negated &&
    (ratio.evaluate (some 6) (some 5)).toOption.getD .undetermined == .undetermined
#guard HistoricalCorpus.supportedEditions.all fun e => check e == some true

end ActualRatioSources.Sessions
