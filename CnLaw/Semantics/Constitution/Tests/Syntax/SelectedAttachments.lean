-- @audit-tag selected-attachments
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«014-EconomicDevelopment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CnLaw.ConstitutionAttachmentChecks
open CnLaw.Semantics.Constitution GeneralPrinciple EconomicDevelopment CollectiveEnterprise
open CultureAndHeritage PersonalFreedom CnLaw.Syntax CnLaw.Syntax.Static

private def casesAt (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article1,article3,article14,article17,article22,article37]).toOption
  let options : List (ProvisionId × List Lean.Name) := [
    (article1.key `stateNature,[`directStateQualifier,`threeQualifiersOfState]),
    (article3.key `centralLocalDivision,[`divisionBackground]),
    (article14.key `developProductivity,[`sharedProductivityPurpose]),
    (article17.key `democraticGovernance,
      if [.enacted1982,.amended1988].contains e then [] else [`personnelOnly]),
    (article22.key `developCulture,[`onlyLiterature]),
    (article37.key `prohibitDetentionAndSearch,[`onlyDeprivation])]
  let noRules : List (SyntaxModelAlternative 10 (fun n (_ : Unit) => n)) := []
  for (k,names) in options do
    let selected ← (db.atEdition k e).toOption
    let choices ← selected.attachments.toOption
    guard (choices.length == names.length)
    if names.isEmpty then
      let .error .unknownCandidate := selected.selectSyntaxModel (some `personnelOnly) 10 noRules | none
    let .ok 10 := selected.selectSyntaxModel none 10 noRules | none
    let .error .unknownCandidate := selected.selectSyntaxModel (some `absent) 10 noRules | none
    for name in names do
      let [choice] := choices.filter (·.key == name) | none
      let .error .noRuleForCandidate := selected.selectSyntaxModel (some name) 10 noRules | none
      if name == `threeQualifiersOfState then
        guard (choice.groups.map (·.map Cursor.spelling) ==
          [["工人阶级领导的"],["以工农联盟为基础的"],["人民民主专政","的"]] &&
          choice.prior.map Cursor.spelling == ["人民民主专政","人民民主专政","社会主义"] &&
          choice.target.spelling == "国家")
  return true

#guard HistoricalCorpus.supportedEditions.all fun e => casesAt e == some true

private def corruptions (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article1]).toOption
  let key := article1.key `stateNature
  let s ← (db.atEdition key e).toOption
  let marker ← (s.syntaxEndpoint `politicalSystem).toOption
  let selected ← s.attachments.toOption
  let [choice] := selected.filter (·.key == `threeQualifiersOfState) | none
  let [candidate] := choice.host.node.row.grammar.details.syntaxCandidates | none
  let corruptions := [
    {candidate with key := none}, {candidate with reason := ""},
    {candidate with key := some `directStateQualifier},
    {candidate with target := `politicalSystem},
    {candidate with fromTargets := [`stateTerm]},
    {candidate with modifiers := [[`leadershipPhrase], [`foundationPhrase], [`politicalSystem,`peoplesDemocraticDictatorshipTerm]]}]
  for change in [none] ++ corruptions.map some do
    let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
      match change with
      | none => if i == marker.id then {row with grammar.details.syntaxRef := none} else row
      | some bad => if i == choice.host.id then
          {row with grammar.details.syntaxCandidates := [bad]} else row
    guard (!validate s s.record.site rows)
    let tree ← certify rows
    let replace (k : ProvisionId) (atEdition : Edition) : Except Failure (Record Label Bindings) :=
      if k == key && atEdition == e then .ok ⟨s.record.site,tree⟩ else db.record k atEdition
    let alt : Registry Edition := {db with record := replace}
    let candidateTree ← (alt.atEdition key e).toOption
    guard (candidateTree.record.tree.index.text == s.record.tree.index.text &&
      candidateTree.attachments.toOption.isNone && candidateTree.auditLocal.toOption.isNone)
  return true

#guard HistoricalCorpus.supportedEditions.all fun e => corruptions e == some true

end CnLaw.ConstitutionAttachmentChecks
