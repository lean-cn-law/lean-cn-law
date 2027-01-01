-- @audit-tag selected-terms
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Reference.Selected
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«035-PoliticalFreedoms»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«047-CreativeFreedom»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CnLaw.Semantics.Constitution.Tests.SelectedTerms
open CnLaw.Syntax.Static GeneralPrinciple PoliticalFreedoms CreativeFreedom

private def verifyParts (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article2,article35,article47]).toOption
  let manage ← (db.atEdition (article2.key `publicManagement) e).toOption
  let freedom ← (db.atEdition (article35.key `politicalFreedoms) e).toOption
  let support ← (db.atEdition (article47.key `encourageCreativeWork) e).toOption
  let economic ← (manage.term `publicManagement.economyAffairs).toOption
  let cultural ← (manage.term `publicManagement.culturalAffairs).toOption
  let [a,b] := economic.segments | none
  let [c,d] := cultural.segments | none
  guard (a.id != c.id && b.id == d.id && a.node.stop ≤ c.node.first &&
    economic.spelling == "经济事业" && cultural.spelling == "文化事业")
  let mut head := none
  for (name,word) in [(`speechFreedomTerm,"言论"),(`publicationFreedomTerm,"出版"),
      (`assemblyFreedomTerm,"集会"),(`associationFreedomTerm,"结社"),
      (`processionFreedomTerm,"游行"),(`demonstrationFreedomTerm,"示威")] do
    let t ← (freedom.term (`politicalFreedoms ++ name)).toOption
    let [activity,right] := t.segments | none
    guard (t.spelling == word ++ "自由" && activity.node.stop ≤ right.node.first &&
      head.all (· == right.id))
    head := some right.id
  let mut uses := 0
  for i in [:support.record.tree.index.nodes.size] do
    let node ← Cursor.at? support i
    if node.node.row.grammar.references.contains (.exported `publicManagement.culturalAffairs) then
      let cite ← (node.resolve `publicManagement.culturalAffairs).toOption
      guard (cite.target.record.site == manage.record.site && cite.origin.id == cultural.origin.id &&
        cite.segments.map (·.id) == [c.id,d.id] &&
        cite.term == `publicManagement.culturalAffairs && node.spelling == cultural.spelling)
      uses := uses + 1
  guard (uses == 1)
  for selectors in [["事业","文化"],["文化","文化"],["和","事业"],["文化","错误"],["文化"]] do
    let rows := manage.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == cultural.origin.id then
        {row with grammar.segments := [(`publicManagement.culturalAffairs,selectors)]}
      else row
    let tree ← certify rows
    let id := article2.key `publicManagement
    let replace (k : ProvisionId) (edition : Edition) : Except Failure (Record Label Bindings) :=
      if k == id && edition == e then .ok ⟨manage.record.site,tree⟩ else db.record k edition
    let amended : Registry Edition := {db with record := replace}
    let changed ← (amended.atEdition id e).toOption
    guard (changed.record.tree.index.text == manage.record.tree.index.text &&
      !validate manage changed.record.site rows &&
      (changed.term `publicManagement.culturalAffairs).toOption.isNone &&
      changed.auditLocal.toOption.isNone)
  return true

#guard HistoricalCorpus.supportedEditions.all fun e => verifyParts e == some true

private def verifyCatalogue (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article1,article2]).toOption
  let first ← (db.atEdition (article1.key `stateNature) e).toOption
  let manage ← (db.atEdition (article2.key `publicManagement) e).toOption
  let entries ← first.declarations.toOption
  let [alliance] := entries.filter (·.spelling == "工农联盟") | none
  guard (alliance.firstToken == 9 && alliance.tokenCount == 3 &&
    alliance.term == declarationId (article1.key `stateNature) `stateNature.workerPeasantAllianceTerm &&
    alliance.term != declarationId (article2.key `publicManagement) `stateNature.workerPeasantAllianceTerm &&
    alliance.source == first.record.site.source && alliance.sourceSegments.isEmpty)
  let [system] := entries.filter (·.spelling == "社会主义") | none
  let [state] := entries.filter (·.spelling == "国家") | none
  guard (system.firstToken == 17 && system.tokenCount == 1 &&
    state.firstToken == 18 && state.tokenCount == 1 &&
    !entries.any (·.spelling == "社会主义国家"))
  let discovery ← manage.declarations.toOption
  let [(culture,[])] := CnLaw.Syntax.Terminology.lookup discovery "文化事业" | none
  let [modifier,head] := culture.sourceSegments | none
  return culture.tokenCount == 0 && culture.firstToken == modifier.firstToken &&
    modifier.text == "文化" && head.text == "事业" &&
    modifier.firstToken + modifier.tokenCount ≤ head.firstToken &&
    culture.source == manage.record.site.source

#guard HistoricalCorpus.supportedEditions.all fun e => verifyCatalogue e == some true

-- The cited source term may first be declared in a native preamble file.
-- Use the same actual registered source roster as the terminology catalogue.
private def selectedTermSourceInputs : List (Article Edition Label Bindings) := registered_articles%

private def checkUse (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor selectedTermSourceInputs).toOption
  let k := article1.key `fundamentalSystem
  let system ← (db.atEdition k e).toOption
  let ban ← (db.atEdition (article1.key `prohibitUndermine) e).toOption
  let regime ← (system.term `fundamentalSystem.socialistSystemTerm).toOption
  let source ← regime.origin.inheritedTerm.toOption
  guard (source == declarationId (article1.key `stateNature) `stateNature.socialismTerm)
  let uses ← ban.termUses.toOption
  let [mention] := uses.filter (·.term == declarationId k `fundamentalSystem.socialistSystemTerm)
    | none
  guard (mention.spelling == regime.spelling && !mention.declaresTerm && mention.models.isEmpty &&
    mention.interpretationSources.isEmpty && mention.source == ban.record.site.source &&
    mention.source != system.record.site.source)
  let anchor ← regime.origin.readingAnchor.toOption
  let [roster] := anchor.node.row.grammar.references.filterMap
    (fun link => match link with | .alternatives (.classification r) => some r | _ => none) | none
  let [word] := (← system.termUses.toOption).filter (·.term == source) | none
  return word.spelling == "社会主义" && word.tokenCount == 1 &&
    word.source == system.record.site.source && !word.declaresTerm &&
    roster.preferred == some `article1SocialismFromFirst &&
    roster.keys == [`article1SocialismGeneral,`article1SocialismAtDate,`article1SocialismFromFirst]

#guard HistoricalCorpus.supportedEditions.all fun e => checkUse e == some true

private def checkDiscovery : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article1]).toOption
  let entries ← (article1.discoverTerms db articlePreparedWindows).toOption
  let declared := entries.filter (·.term ==
    declarationId (article1.key `fundamentalSystem) `fundamentalSystem.socialistSystemTerm)
  let [late] := entries.filter (·.term ==
    declarationId (article1.key `partyLeadership) `partyLeadership.cpcTerm) | none
  let [(grouped,_)] := CnLaw.Syntax.Terminology.lookup declared "社会主义制度" | none
  return declared.length == 6 && late.source.provision.edition == "2018-03-11" &&
    grouped.recordedWindows.map Prod.fst == declared.map (·.source.provision.edition) &&
    grouped.recordedWindows.all (·.2.isSome)

#guard checkDiscovery == some true

end CnLaw.Semantics.Constitution.Tests.SelectedTerms
