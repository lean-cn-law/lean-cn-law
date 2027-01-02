-- @audit-tag terminology
import CnLaw.Kernel.Syntax.Reference.Selected
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Reference.Competition.Proofs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Shared.ActionVocabulary

open CnLaw.Semantics.Constitution.Tests.Sources

/-! Source discovery is independent of the printed name of the Lean module.
SelectedTerms checks token offsets, segmented names and reuse. SelectedAttachments
checks the two alternative parses. InterpretationEvidence checks external proposals
and difference witnesses. Here the actual first article binds them to its sources. -/
namespace CnLaw.TerminologyCatalogueChecks
open CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel CnLaw.Objects
open CnLaw.Semantics.Constitution GeneralPrinciple CnLaw.TemporalValidity

open Lean Elab Command in
run_cmd do
  if (← getEnv).header.moduleNames.contains `CnLaw.Semantics.Shared.PoliticalConcepts then
    throwError "Article 1 imports the legacy political vocabulary"
  if Lean.Linter.isDeprecated (← getEnv) ``GeneralPrinciple.article1 then
    throwError "the canonical declaration is deprecated"

#guard CnLaw.Semantics.Shared.ActionVocabulary.leadingWords [("lead", ["lead"])] "lead this unit" ==
  some (["lead"], " this unit")

private def sourceInputs : List (Article Edition Label Bindings) := registered_articles%
private def sources := HistoricalCorpus.registryFor sourceInputs
private def common := articlePreparedWindows.retainedWindow
  (articlePreparedWindows.recordedFrom .enacted1982)
private def featureWindow := RecordedWindow.fromDay
  (articlePreparedWindows.retainedWindow [.amended2018])

private def checkSyntax (e : Edition) : Option Bool := do
  let db ← sources.toOption
  let first ← (db.atEdition (article1.key `stateNature) e).toOption
  let word := fun name => (query first (`stateNature ++ name)).toOption.map Hit.cursor
  let workers ← word `workers
  let alliance ← word `alliance
  let regime ← word `regime
  let lead ← word `leading
  let leadPhrase ← word `leadershipRef
  let foundation ← word `foundationRef
  guard (workers.identity == some ⟨"cn.constitution.workerClass"⟩ &&
    alliance.identity == some ⟨"cn.constitution.workerPeasantAlliance"⟩ &&
    (← word `allianceHead).identity == alliance.identity &&
    regime.identity == some ⟨"cn.constitution.peoplesDemocraticDictatorship"⟩ &&
    (← (← word `workerClassHead).binding).referent == some RelationClaims.Category.socialClassRef &&
    (← (← word `workerPersonKind).binding).referent == some RelationClaims.Category.personRef)
  let [subject,verb,particle] ← leadPhrase.children | none
  let [intro,object,link,relation,ending] ← foundation.children | none
  guard (subject.id == workers.id && subject.node.row.grammar.dependency == some .nsubj &&
    verb.id == lead.id && particle.spelling == "的" &&
    object.id == alliance.id && object.node.row.grammar.dependency == some .obl &&
    intro.spelling == "以" && link.spelling == "为" && ending.spelling == "的" &&
    relation.id == (← word `foundationRelation).id &&
    foundation.node.row.grammar.dependency == some .conj)
  let group ← foundation.parent?
  let [left,separator,right] ← group.children | none
  guard (left.id == leadPhrase.id && right.id == foundation.id && separator.spelling == "、" &&
    separator.node.row.value.isNone && group.node.row.grammar.dependency == some .acl)
  let container ← group.parent?
  let [modifier,head] ← container.children | none
  guard (modifier.id == group.id && head.id == regime.id && head.identity != lead.identity)
  -- Both markers belong to the same relative clause. Neither can be
  -- reassigned to the neighbouring action by a same-typed substitution.
  for mark in [intro,link] do
    guard ((← mark.parent?).id == foundation.id && mark.id != particle.id &&
      (← (← (← mark.parent?).parent?).parent?).id == container.id)
  let third ← (first.syntaxEndpoint `politicalSystem).toOption
  let tokens := first.record.tree.index.nodes.filterMap fun n => match n.row.shape with
    | .token text => some (text,n.first,n.stop,n.row.grammar.facets)
    | _ => none
  let markers := tokens.filter (·.1 == "的")
  guard (tokens.size == 20 && tokens.back?.map (·.1) == some "。" &&
    markers.map (·.2.1) == #[particle.node.first,ending.node.first,third.node.first] &&
    (markers.map (·.2.2.2)).toList.eraseDups.length == 3)
  let choices ← first.attachments.toOption
  let [direct] := choices.filter (·.key == `directStateQualifier) | none
  guard (direct.host.spelling == "工人阶级领导的、以工农联盟为基础的人民民主专政的" &&
    direct.target.spelling == "国家" && direct.prior.map Cursor.spelling == ["社会主义"])
  return first.record.site.source.provision.edition == first.ref.key

#guard HistoricalCorpus.supportedEditions.all fun e => checkSyntax e == some true

private def checkCatalogue : Option Bool := do
  let db ← sources.toOption
  let mut addresses := []
  let mut origins := []
  for e in HistoricalCorpus.supportedEditions do
    let first ← (db.atEdition (article1.key `stateNature) e).toOption
    let system ← (db.atEdition (article1.key `fundamentalSystem) e).toOption
    let ban ← (db.atEdition (article1.key `prohibitUndermine) e).toOption
    for s in [first.record.site,system.record.site,ban.record.site] do
      addresses := s :: addresses
    origins := first.record.site.source :: origins
    let firstTerms ← first.declarations.toOption
    let systemTerms ← system.declarations.toOption
    let [systemEntry] := systemTerms.filter (·.term ==
      declarationId (article1.key `fundamentalSystem) `fundamentalSystem.socialistSystemTerm) | none
    guard (systemEntry.interpretationSources ==
      [declarationId (article1.key `stateNature) `stateNature.socialismTerm])
    let banTerms ← ban.declarations.toOption
    let terms := firstTerms ++ systemTerms ++ banTerms
    for text in ["工人阶级","工农联盟","组织","个人","人民民主专政","社会主义制度","社会主义","破坏","中华人民共和国"] do
      let [(entry,[])] := Terminology.lookup terms text | none
      guard (entry.lexicalDefinition.isNone && entry.officialInterpretation.isNone)
    let [country] := (← system.termUses.toOption).filter (·.spelling == "中华人民共和国") | none
    guard (country.term == declarationId (article1.key `stateNature) `stateNature.prcTerm &&
      !country.declaresTerm && country.source == system.record.site.source &&
      (← (first.term `stateNature.prcTerm).toOption).origin.identity == some ⟨"cn-prc"⟩ &&
      (← (query system `fundamentalSystem.classification).toOption).cursor.identity ==
        some ⟨"cn.constitution.socialistSystem"⟩)
    let status ← (first.term `stateNature.stateTerm).toOption
    guard ((← status.origin.binding).referent == some (.organizationType ⟨"state"⟩))
    let party := (db.atEdition (article1.key `partyLeadership) e).toOption
    if e != .amended2018 then
      guard (party.isNone)
    else
      let p ← party
      addresses := p.record.site :: addresses
      let cpc ← (p.term `partyLeadership.cpcTerm).toOption
      guard (cpc.origin.spelling == "中国共产党" && cpc.origin.identity == some ⟨"cn-cpc"⟩)
      let entries := terms ++ (← p.declarations.toOption)
      let leads := Terminology.lookup entries "领导"
      guard ((leads.map (·.1.term)).eraseDups.length == 2)
      let worker ← (first.term `stateNature.workerLeadershipTerm).toOption
      let political ← (p.term `partyLeadership.partyLeadershipTerm).toOption
      guard (worker.origin.identity != political.origin.identity)
      let context : RequiredEditionContext := ⟨p.record.site.source,featureWindow⟩
      let wrong := {context with source.quotation := ban.record.site.source.quotation}
      guard (!context.activeOn 20180310 && context.activeOn 20180311 &&
        context.admittedIn system.record.site.source [context.source] &&
        wrong.activeOn 20180311 && !wrong.admittedIn system.record.site.source [context.source])
      let current ← (query system `fundamentalSystem.socialismInterpretations).toOption
      let certified ← (article1.autoCompetition db `fundamentalSystem `socialismInterpretations
        (articlePreparedWindows.windowIndex (articlePreparedWindows.recordedFrom .enacted1982))).toOption
      let contest := certified.contest
      guard (certified.selected.record.site == system.record.site && certified.origin.id == current.id &&
        contest.context == some context.source)
      let descriptions := [
        (`article1SocialismGeneral,"一般归类",none),
        (`article1SocialismAtDate,"指定日期的制度归类",some context),
        (`article1SocialismFromFirst,"第一款限定",none)]
      let use ← (contest.termEntry descriptions).toOption
      guard ((contest.termEntry descriptions.reverse).toOption.isNone && !use.declaresTerm &&
        use.source == system.record.site.source && contest.proof.certificates.size == 3)
      let [(_,proposals)] := Terminology.lookup (use :: entries) "社会主义" | none
      guard (proposals.length == 3 && proposals.all fun (offer,origin) =>
        origin.source == system.record.site.source && offer.comparedWith.length == 2 &&
        offer.proofNode == some `fundamentalSystem.socialismInterpretations &&
        !offer.proposal.startsWith "非默认：")
      let [dated] := proposals.filterMap (·.1.requiredContext) | none
      guard (dated.source == context.source && dated.activeOn 20180311 && !dated.activeOn 20180310)
      let derived ← (ban.termUses).toOption
      let [useSystem] := derived.filter (·.spelling == "社会主义制度") | none
      guard (useSystem.models.isEmpty && !useSystem.declaresTerm)
      let renamed := {article1 with symbols := `RenamedAuthor}
      guard (renamed.symbols != article1.symbols && [`stateNature,`fundamentalSystem,
        `partyLeadership,`prohibitUndermine].all (fun owner => renamed.key owner == article1.key owner))
      -- These article-specific source/choice checks are regressions, not
      -- author-supplied witness programs or certified facts.
      let inherited ← (query ban `prohibitUndermine.systemReading).toOption
      let cited ← (inherited.cursor.resolve `fundamentalSystem.socialistSystemTerm).toOption
      let anchor ← cited.origin.readingAnchor.toOption
      guard (cited.targetKey == article1.key `fundamentalSystem && anchor.id == current.id &&
        cited.target.record.site == system.record.site)
      for request in [none,some `article1SocialismGeneral,some `article1SocialismAtDate,some `article1SocialismFromFirst] do
        let choice ← (contest.choose request).toOption
        guard (choice.key == request.getD `article1SocialismFromFirst)
      let .error .missingField := contest.choose (some `notDeclared) | none
  let head :: tail := origins | none
  return addresses.length == 19 && addresses.eraseDups.length == 19 && origins.length == 6 &&
    (origins.map (·.provision.edition)).eraseDups.length == 6 &&
    tail.all fun text => text.quotation == head.quotation &&
      text.provision == { head.provision with edition := text.provision.edition }

#guard checkCatalogue == some true

-- A proof-only roster must reject an actual node bearing both local and
-- inherited readings. The selected-cursor runtime already rejects this conflict.
#guard
  let conflicting := {article1 with sentences := article1.sentences.map fun (sentence : Sentence Label Bindings) =>
    { sentence with rows := sentence.rows.map fun (timed : TimedRow Label Bindings) =>
      if timed.row.names.contains `fundamentalSystem.socialismInterpretations then
        { timed with row := { timed.row with grammar := { timed.row.grammar with
          references := timed.row.grammar.references ++ [Link.inherited `stateNature.socialismTerm] } } }
      else timed } }
  (conflicting.proofReadings? `fundamentalSystem `socialismInterpretations).isNone

-- These are the original arbitrary-query proof obligations, now instantiated
-- by the actual declared alternatives instead of a separately written program.
private def roster := (article1.proofReadings? `fundamentalSystem `socialismInterpretations).get (by decide)
private def generalAlternative := (roster.alternatives.find? (·.key == `article1SocialismGeneral)).get (by decide)
private def datedAlternative := (roster.alternatives.find? (·.key == `article1SocialismAtDate)).get (by decide)
private def generalReading := (generalAlternative.interpretation roster.window none).get (by decide)
private def datedReading (context : RequiredEditionContext) :=
  (datedAlternative.interpretation roster.window (some context)).get (by rfl)

example (q : ClassificationQuery Int) (context : RequiredEditionContext)
    (general : generalReading.judgesObjectAt q true)
    (limited : (datedReading context).judgesObjectAt q false) :
    generalReading.judgesObjectAt q true ∧
      ¬ (datedReading context).judgesObjectAt q true :=
  ⟨general, fun positive => Bool.noConfusion
    ((datedReading context).judgesObjectAt_unique q limited positive)⟩

example (q : ClassificationQuery Unit) (source : LawSource.SourceText) (answer : Bool) :
    ¬ (datedReading ⟨source,featureWindow⟩).judgesObjectAt
        { q with clock := { legalDay := fun _ => 20040314 } } answer := by
  intro applicable
  have inForce := applicable.1
  have atUnit : q.instant = () := Subsingleton.elim _ _
  rw [atUnit] at inForce
  dsimp only at inForce
  unfold RecordedWindow.inForceAt at inForce
  revert inForce
  decide

-- A same-key changed program in an unselected source must not receive the
-- actual registry's certificate, even when its source spelling is unchanged.
private def forgeAlternative (a : ReadingAlternative) : ReadingAlternative :=
  if a.key == `article1SocialismGeneral then { a with program := datedAlternative.program } else a

private def forgeLink (link : Link) : Link :=
  match link with
  | .alternatives (.classification r) => .alternatives (.classification { r with alternatives := r.alternatives.map forgeAlternative })
  | _ => link

private def forgeRow (timed : TimedRow Label Bindings) : TimedRow Label Bindings :=
  if timed.row.names.contains `fundamentalSystem.socialismInterpretations then
    { timed with row := { timed.row with grammar := { timed.row.grammar with
      references := timed.row.grammar.references.map forgeLink } } }
  else timed

private def forgeSentence (sentence : Sentence Label Bindings) : Sentence Label Bindings :=
  { sentence with rows := sentence.rows.map forgeRow }

#guard (show Option Bool from do
  let db ← sources.toOption
  let changed : Article Edition Label Bindings :=
    { article1 with sentences := article1.sentences.map forgeSentence }
  return (changed.autoCompetition db `fundamentalSystem `socialismInterpretations
    (articlePreparedWindows.windowIndex (articlePreparedWindows.recordedFrom .enacted1982))).isOk == false).getD false

end CnLaw.TerminologyCatalogueChecks
