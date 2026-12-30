-- @audit-tag authority-identity
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«100-LocalLegislation»

open CnLaw.Semantics.Constitution.Tests.Sources

open CnLaw CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution GeneralPrinciple CongressStatus LocalLegislation

-- Stable identifiers originate only on their actual owner nodes, without
-- importing the legacy organization/legislation authority engine. No power,
-- appointment, existence or approval follows merely from this identity.
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor [article2,article57,article100]).toOption
  let first ← (db.atEdition (article2.key `powerOrgans) e).toOption
  let second ← (db.atEdition (article57.key `standing) e).toOption
  let third ← (db.atEdition (article100.key `provinceLegislation) e).toOption
  let npc ← (query first `powerOrgans.npc).toOption
  let committee ← (query second `standing.committee).toOption
  let recipient ← (query third `provinceLegislation.recipient).toOption
  let npcTerm ← (first.term `powerOrgans.npcTerm).toOption
  let committeeTerm ← (second.term `standing.npcscTerm).toOption
  let [reference] := recipient.node.row.grammar.references.filterMap (fun r => match r with | .exported n => some n | _ => none) | none
  let cited ← (recipient.cursor.resolve reference).toOption
  return npc.cursor.objectId.toOption == some ⟨"cn-npc"⟩ &&
    committee.cursor.objectId.toOption == some ⟨"cn-npcsc"⟩ &&
    recipient.cursor.objectId.toOption == committee.cursor.objectId.toOption &&
    recipient.node.row.value.isNone && cited.targetKey == article57.key `standing &&
    npcTerm.spelling == "全国人民代表大会" && committeeTerm.spelling == "全国人民代表大会常务委员会" &&
    cited.origin.spelling == committeeTerm.spelling).getD false
