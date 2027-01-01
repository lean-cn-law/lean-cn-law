import tests.fixtures.authoring.support.StaticSourceFixture
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.DeadlineEvidence
import CnLaw.Kernel.Syntax.Reference.Competition.Grouping
import CnLaw.Kernel.Syntax.Artifact.Codec
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeMixedConditionInputs
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-mixed-condition-inputs" titled "Native mixed condition inputs" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S prohibition source 1 "1" model rule := prohibition.kind
    | NOUN .nsubj
      | NOUN .any as categories condition
        | NOUN "Rules" => model first : ObjectId := ⟨"fixture.mixed.first"⟩ => { explanation := "First eligible kind." }
        | CCONJ " or "
        | NOUN "orders" .conj => model second : ObjectId := ⟨"fixture.mixed.second"⟩ => { explanation := "Second eligible kind." }
    | VERB condition conflict
      | AUX " must not " .aux => model kind : NKind := .prohibition => { explanation := "Prohibition." }
      | VERB "conflict" => model conflict : ObjectId := ⟨"fixture.mixed.conflict"⟩ => { explanation := "Actual independent prohibited occurrence." }
      | ADP .adjunction .obl
        | ADP " with ", { explanation := "The actual comparison standard." }
        | NOUN "law" .obl => model standard : ObjectId := ⟨"fixture.mixed.standard"⟩ => { explanation := "Actual standard." }
    | PUNCT "."
  | S multiple source 1 "2"
    | NOUN .nsubj
      | NOUN .any as holders condition,
          { interpretations :=
              { alternatives :=
                  [{ key := `both, program := .grouping `multiple.holders .all [.literal] "Joint hypothesis" "Synthetic facts only" },
                   { key := `either, program := .grouping `multiple.holders .any [.systematic] "Separate hypothesis" "Synthetic facts only" }]
                window := .retainedFrom .enactedinitial } }
        | NOUN "A" => model holderA : ObjectId := ⟨"fixture.mixed.A"⟩ => { explanation := "First subject kind." }
        | CCONJ " or "
        | NOUN "B" .conj => model holderB : ObjectId := ⟨"fixture.mixed.B"⟩ => { explanation := "Second subject kind." }
    | VERB
      | VERB "uses " => model action : ObjectId := ⟨"fixture.mixed.use"⟩ => { explanation := "Actual action." }
      | NOUN .obj
        | NOUN .any as targets condition
          | NOUN "A" => model targetA : ObjectId := multiple.holderA => { explanation := "Same object identity, different actual role." }
          | CCONJ " or "
          | NOUN "C" .conj => model targetC : ObjectId := ⟨"fixture.mixed.C"⟩ => { explanation := "Another target kind." }
      | ADP .adjunction .obl
        | ADP " in ", { explanation := "An independently observed oblique." }
        | NOUN .obl
          | NOUN .any as contexts condition
            | NOUN "D" => model contextD : ObjectId := ⟨"fixture.mixed.D"⟩ => { explanation := "First context." }
            | CCONJ " or "
            | NOUN "E" .conj => model contextE : ObjectId := ⟨"fixture.mixed.E"⟩ => { explanation := "Second context." }
    | PUNCT "."

private def states := [FactStatus.established,.negated,.undetermined]

private abbrev Input := Static.Article Edition Label Bindings

-- Independent fixture source text; not a quotation reconstructed from the tree.
private def selectedRegistry (a : Input)
    (print : Lean.Name → Option (ArticleId × String × String)) : Option (Registry Edition) := do
  let pin := fun (id : ProvisionId) (e : Edition) => do
    let sentence ← a.sentences.find? fun s => a.key s.owner == id
    let ref ← editionFamily.reference? e
    let (number,para,words) ← print sentence.owner
    return (⟨id,⟨"fixture","mixed-digest",number,[← para.toNat?]⟩,.paragraph para,
      LawSource.SourceText.inEdition ref number para words⟩ : Site)
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? fun e => editionFamily.reference? e == some ref
    pin id e) pin [a]).toOption

private def mixedRegistryFor (article : Input) := selectedRegistry article fun n =>
  if n == `prohibition then some (1,"1","Rules or orders must not conflict with law.")
  else if n == `multiple then some (1,"2","A or Buses A or C in D or E.") else none

private def mixedRegistry := mixedRegistryFor fixture

-- Round-trip the ACTUAL typed grouping roster, not fabricated classification
-- metadata. Wire decoding alone does not authenticate a source's reading.
open CnLaw.Syntax.Static.Artifact in
private def mutateGrouping (packet : Packet) (f : GroupingReadings → GroupingReadings) : Packet :=
  {packet with articles := packet.articles.map fun article =>
    {article with sentences := article.sentences.map fun sentence =>
      {sentence with rows := sentence.rows.map fun row =>
        {row with row := {row.row with grammar := {row.row.grammar with
          references := row.row.grammar.references.map fun link =>
            match link with
            | .alternatives (.conditionGrouping roster) => .alternatives (.conditionGrouping (f roster))
            | _ => link}}}}}}

open CnLaw.Syntax.Static.Artifact in
private def selectedGroupingIn (article : Input) (edition : Edition) : Option GroupingReadings := do
  let db ← mixedRegistryFor article
  let s ← (db.atEdition (article.key `multiple) edition).toOption
  let holder ← (query s `multiple.holders).toOption
  let (_, .conditionGrouping roster) ← holder.cursor.selectedReadingDeclaration.toOption | none
  return roster

open CnLaw.Syntax.Static.Artifact in
private def groupingPacketChecks : Option Bool := do
  let packet ← (Packet.fromArticles "native-mixed-condition-inputs" articleOrdinals
    editionFamily.reference? [fixture]).toOption
  let maxBytes := 64*1024*1024
  let wire := encode packet
  let checked ← (verify maxBytes packet wire).toOption
  guard (agrees checked.decoded packet)
  let [article] ← (checked.decoded.toArticles "native-mixed-condition-inputs" articleOrdinals
    editionFamily.reference?).toOption | none
  let editions := [Edition.enactedinitial,.amendedlater]
  guard (editions.all fun edition =>
    (selectedGroupingIn fixture edition).isSome &&
      selectedGroupingIn fixture edition == selectedGroupingIn article edition)
  guard ([3,4,5].all fun schema =>
    let old := {packet with schema}
    !(decode maxBytes (encode old)).isOk && !(verify maxBytes packet (encode old)).isOk)
  let wrongTarget := mutateGrouping packet fun roster =>
    {roster with alternatives := roster.alternatives.map fun alternative =>
      {alternative with program := {alternative.program with program :=
        {alternative.program.program with target := `multiple.targets}}}}
  let wrongStatus := mutateGrouping packet fun roster =>
    {roster with alternatives := roster.alternatives.map fun alternative =>
      {alternative with program := {alternative.program with status := .activeAuthoritative}}}
  let badKey := mutateGrouping packet fun roster =>
    {roster with alternatives := roster.alternatives.map fun alternative =>
      {alternative with key := `both}}
  let forgedRejected := fun forged => (show Option Bool from do
    guard (forged != packet)
    let input := encode forged
    let decoded ← (decode maxBytes input).toOption
    guard (agrees decoded forged && !(verify maxBytes packet input).isOk)
    let [changed] ← (decoded.toArticles "native-mixed-condition-inputs" articleOrdinals
      editionFamily.reference?).toOption | none
    -- Ensure the selected source actually exists; failure must be in the
    -- shared reading declaration, not an empty/unavailable registry.
    let db ← mixedRegistryFor changed
    return editions.all fun edition => ((do
      let s ← (db.atEdition (changed.key `multiple) edition).toOption
      let holder ← (query s `multiple.holders).toOption
      return holder.cursor.selectedReadingDeclaration.toOption.isNone) : Option Bool) == some true)
  return [wrongTarget,wrongStatus,badKey].all fun forged => forgedRejected forged == some true

#guard groupingPacketChecks == some true

private def prohibitionChecks (edition : Edition) : Option Bool := do
  let db ← mixedRegistry
  let s ← (db.atEdition (fixture.key `prohibition) edition).toOption
  let hit ← (query s `prohibition.rule).toOption
  let plan ← (interpretAssessment hit).toOption
  let first ← (query s `prohibition.first).toOption
  let second ← (query s `prohibition.second).toOption
  let clash ← (query s `prohibition.conflict).toOption
  let modal ← (query s `prohibition.kind).toOption
  let standard ← (query s `prohibition.standard).toOption
  let parent ← clash.cursor.parent?
  let oblique ← parent.role .obl
  let (_,actualStandard) ← oblique.adposition .obl
  let keys := [`prohibition.first,`prohibition.second,`prohibition.conflict]
  guard (plan.inputs == keys && actualStandard.id == standard.id &&
    modal.cursor.modality == some .prohibition &&
    standard.cursor.identity == some ⟨"fixture.mixed.standard"⟩)
  let changed ← certify (s.record.tree.rows.set first.id
    {first.node.row with input := none})
  guard (changed.index.text == s.record.tree.index.text && !validate s s.record.site changed.rows)
  return (evidence first).site == (evidence second).site &&
    (evidence clash).site == s.record.site &&
    states.all fun scope => states.all fun a => states.all fun b => states.all fun c =>
      let facts := fun name => ((keys.zip [a,b,c]).lookup name).getD .undetermined
      let answer := plan.evaluate facts
      scope.and answer.status == scope.and ((a.or b).and c) &&
        answer.observations == keys.zip [a,b,c]

#guard [Edition.enactedinitial,.amendedlater].all fun e => prohibitionChecks e == some true

-- Source identity separates the same A value in independent subject and
-- object groups. Legacy positional map arities are not the evidence API.
private def multipleChecks (edition : Edition) : Option Bool := do
  let db ← mixedRegistry
  let s ← (db.atEdition (fixture.key `multiple) edition).toOption
  let hA ← (query s `multiple.holderA).toOption
  let tA ← (query s `multiple.targetA).toOption
  let h ← (query s `multiple.holders).toOption
  let t ← (query s `multiple.targets).toOption
  let c ← (query s `multiple.contexts).toOption
  let hp ← (interpretAssessment h).toOption
  let tp ← (interpretAssessment t).toOption
  let cp ← (interpretAssessment c).toOption
  let root ← (query s `multiple).toOption
  let all ← (interpretAssessment root).toOption
  let keys := [`multiple.holderA,`multiple.holderB,`multiple.targetA,`multiple.targetC,
    `multiple.contextD,`multiple.contextE]
  guard (hp.inputs == keys.take 2 && tp.inputs == (keys.drop 2).take 2 &&
    cp.inputs == keys.drop 4 && all.inputs == keys && hA.id != tA.id &&
    hA.cursor.identity == tA.cursor.identity && (evidence hA).first != (evidence tA).first)
  let facts := fun name => ((keys.zip [.established,.negated,.undetermined,.established,.negated,.established]).lookup name).getD .undetermined
  let role := FactRole.state ⟨"fixture.case.person"⟩ ⟨"fixture.mixed.A"⟩
  let hk : FactKey Nat := ⟨s.record.site,hA.id,1,role⟩
  let tk : FactKey Nat := ⟨s.record.site,tA.id,1,role⟩
  return (hp.evaluate facts).status == .established && (tp.evaluate facts).status == .established &&
    (cp.evaluate facts).status == .established && (all.evaluate facts).status == .established &&
    hk.read [(hk,.established),(tk,.undetermined)] == .established &&
    tk.read [(hk,.established)] == .undetermined &&
    hk.read [(hk,.established),(hk,.negated)] == .undetermined &&
    ({hk with instanceId := 2}).read [(hk,.established)] == .undetermined &&
    (query s `multiple.wrong).toOption.isNone

#guard [Edition.enactedinitial,.amendedlater].all fun e => multipleChecks e == some true

-- Both hypothetical group readings use the same actual selected source and
-- ordered source operands. Only the named subject grouping changes.
private def groupingReadingChecks (edition : Edition) : Option Bool := do
  let db ← mixedRegistry
  let s ← (db.atEdition (fixture.key `multiple) edition).toOption
  let root ← (query s `multiple).toOption
  let holders ← (query s `multiple.holders).toOption
  let targets ← (query s `multiple.targets).toOption
  let holderA ← (query s `multiple.holderA).toOption
  let (both, bothLocations) ← (interpretGroupReadingLocated root holders .all).toOption
  let (either, eitherLocations) ← (interpretGroupReadingLocated root holders .any).toOption
  let (ordinary, ordinaryLocations) ← (interpretLocated root).toOption
  let keys := [`multiple.holderA,`multiple.holderB,`multiple.targetA,`multiple.targetC,
    `multiple.contextD,`multiple.contextE]
  guard (both.inputs == keys && either.inputs == keys && ordinary.inputs == keys &&
    bothLocations == eitherLocations && bothLocations == ordinaryLocations)
  guard ((interpretGroupReadingLocated holders targets .all).toOption.isNone &&
    (interpretGroupReadingLocated root holderA .all).toOption.isNone &&
    (interpretGroupReadingLocated root holders (.not .all)).toOption.isNone)
  return states.all fun a => states.all fun b => states.all fun c =>
    states.all fun d => states.all fun e => states.all fun f =>
      let facts := fun name => ((keys.zip [a,b,c,d,e,f]).lookup name).getD .undetermined
      both.evaluate facts == ((a.and b).and (c.or d)).and (e.or f) &&
        either.evaluate facts == ordinary.evaluate facts &&
        either.evaluate facts == ((a.or b).and (c.or d)).and (e.or f)

#guard [Edition.enactedinitial,.amendedlater].all fun e => groupingReadingChecks e == some true

-- Actual declared grouping, exact selected source and typed observations.
-- These admissions are intentionally synthetic, not cases under any real law.
private def actualGroupingCompetition (edition : Edition) (instant : TemporalValidity.Day) : Option Bool := do
  let db ← mixedRegistry
  let s ← (db.atEdition (fixture.key `multiple) edition).toOption
  let holder ← (query s `multiple.holders).toOption
  let unrelated ← (query s `multiple.targets).toOption
  let group ← (holder.declaredGroupingPlans holder).toOption
  let (rawAnchor,rawDeclaration) ← (s.record.tree.index.readingDeclarationAt holder.id).toOption
  let (actualAnchor,actualDeclaration) ← holder.cursor.selectedReadingDeclaration.toOption
  guard (rawAnchor == actualAnchor.id && rawDeclaration == actualDeclaration &&
    rawAnchor == holder.id &&
    (holder.cursor.authenticateReadingDeclaration actualDeclaration).isOk)
  let (plan,locations) ← (interpretLocated holder).toOption
  let points ← (s.record.tree.index.conditionInputPoints holder.id
    plan.inputs locations).toOption
  let (_,inputs) ← holder.conditionInputs.toOption
  let [firstOwner,secondOwner] := locations | none
  let swapped := [(firstOwner.1,secondOwner.2),(secondOwner.1,firstOwner.2)]
  guard (inputs.map (fun input => (input.name,input.owner.id,input.binding.id)) ==
      points.map (fun point => (point.name,point.ownerId,point.bindingId)) &&
    (s.record.tree.index.conditionInputPoints unrelated.id
      plan.inputs locations).toOption.isNone &&
    (s.record.tree.index.conditionInputPoints holder.id
      plan.inputs swapped).toOption.isNone &&
    (s.record.tree.index.conditionInputPoints holder.id
      [firstOwner.1,firstOwner.1] [firstOwner,firstOwner]).toOption.isNone)
  guard ((unrelated.declaredGroupingPlans holder).toOption.isNone &&
    (holder.declaredGroupingPlans unrelated).toOption.isNone &&
    group.roster.preferred.isNone &&
    group.roster.alternatives.all (fun row => row.program.status == .unverified) &&
    group.plans.all (fun (_,plan) =>
      plan.inputs.map (fun input => (input.name,input.owner.id,input.binding.id)) ==
        group.inputs.map (fun input => (input.name,input.owner.id,input.binding.id))))
  let event : DatedOccurrenceKey TemporalValidity.Day := ⟨⟨"hypothetical:group-event"⟩,instant⟩
  let person : ObjectId := ⟨"hypothetical:group-person"⟩
  let empty ← (group.prepareCase event person []).toOption
  let [(_,first),(_,second)] := empty.demands | none
  let opposite ← (group.prepareCase event person [(first,.established),(second,.negated)]).toOption
  let otherEvent := {event with event := ⟨"hypothetical:other-event"⟩}
  let wrongOccurrence ← (group.prepareCase otherEvent person [(first,.established),(second,.negated)]).toOption
  let wrongPerson ← (group.prepareCase event ⟨"hypothetical:other-person"⟩
      [(first,.established),(second,.negated)]).toOption
  let conflicting ← (group.prepareCase event person
      [(first,.established),(first,.negated),(second,.negated)]).toOption
  let windows := articlePreparedWindows.windowIndex articleOrdinals.editions
  let clock := TemporalValidity.dateClock
  let candidates := group.candidates windows clock
  let certificates := group.certificates windows clock [(opposite,instant)]
  let admitted ← (group.hypotheticalCases event person 9 (fun _ => true)).toOption
  let automatic := group.certificates windows clock admitted
  guard (admitted.length == 9 && automatic.size == 1 &&
    (group.hypotheticalCases event person 8 (fun _ => true)).toOption.isNone)
  let rejected ← (group.hypotheticalCases event person 9 (fun _ => false)).toOption
  guard (rejected.isEmpty && (group.certificates windows clock rejected).isEmpty)
  let missing := NodeCompetition.missingPairs (NodeCompetition.coverage candidates certificates)
  let noDifference := fun cases =>
    !(NodeCompetition.missingPairs (NodeCompetition.coverage candidates
      (group.certificates windows clock cases))).isEmpty
  return opposite.statuses == [(`both,.negated),(`either,.established)] &&
    missing.isEmpty && certificates.size == 1 &&
    noDifference [(empty,instant),(wrongOccurrence,instant),(wrongPerson,instant),(conflicting,instant)] &&
    noDifference [(opposite,instant+1)]

#guard actualGroupingCompetition .enactedinitial 20260101 == some true
#guard actualGroupingCompetition .amendedlater 20270101 == some true



-- The condition compiler supplies exact ordered operands and typed source
-- locations. Malformed binding maps are distinct from absent observations.
private def bindingChecks (edition : Edition) : Option Bool := do
  let db ← mixedRegistry
  let s ← (db.atEdition (fixture.key `multiple) edition).toOption
  let root ← (query s `multiple).toOption
  let located ← root.conditionPlan.toOption
  let plan := located.plan
  let inputs := located.inputs
  let keys ← inputs.mapM fun input => do
    let identity ← input.binding.objectId.toOption
    return (input.name, (⟨s.record.site,input.owner.id,1,
      .state ⟨"fixture.case.person"⟩ identity⟩ : FactKey Nat))
  let [first,second,third,fourth,fifth,sixth] := keys | none
  let anchors := inputs.map (·.owner)
  let typed := checkLocatedConditionBindings plan inputs anchors
  guard ((typed keys).isOk)
  let certified ← (located.certify anchors).toOption
  let bound ← (certified.bind keys).toOption
  let truth := keys.map fun (_,key) => (key,FactStatus.established)
  guard (bound.evaluate truth == .established && bound.evaluate [] == .undetermined)
  let malformed := [first :: keys,keys.tail,keys ++ [(`foreign.input,first.2)],
    second :: first :: [third,fourth,fifth,sixth],
    first :: (second.1,first.2) :: [third,fourth,fifth,sixth],
    (first.1,{first.2 with instanceId := 2}) :: keys.tail]
  -- Event identity is checked by the runtime binder, while all source
  -- locations were checked against the selected typed inputs upstream.
  guard (malformed.all fun bad => (bindConditionObservations plan bad).toOption.isNone)
  let other := if edition == .enactedinitial then Edition.amendedlater else .enactedinitial
  let wrong ← (db.atEdition (fixture.key `multiple) other).toOption
  let badSite := (first.1,{first.2 with site := wrong.record.site}) :: keys.tail
  let badOwner := (first.1,{first.2 with occurrence := second.2.occurrence}) :: keys.tail
  let a :: b :: rest := anchors | none
  let badAnchor := b :: a :: rest
  let allWrongSite := keys.map fun (name,key) => (name,{key with site := wrong.record.site})
  let allWrongAnchor := keys.map fun (name,key) => (name,{key with occurrence := key.occurrence+1000})
  guard ((certified.bind allWrongSite).toOption.isNone && (certified.bind allWrongAnchor).toOption.isNone)
  return (typed badSite).toOption.isNone && (typed badOwner).toOption.isNone &&
    (checkLocatedConditionBindings plan inputs badAnchor keys).toOption.isNone &&
    (bindConditionObservations plan badSite).toOption.isNone

#guard [Edition.enactedinitial,.amendedlater].all fun e => bindingChecks e == some true

-- An edition-specific coordinator belongs to the matching actual condition
-- operand. The stable condition is not assigned a spurious conjunct role.
open Lean in
run_cmd do
  let env ← getEnv
  let parseLine := fun text => (Parser.runParserCategory env `articleIndentedLine text).toOption
  let parseWindow := fun text => (Parser.runParserCategory env `articleNodeWindow text).toOption
  let some old := parseLine "| VERB through .enactedinitial\n  | VERB \"qualify\"" | throwError "old condition syntax"
  let some stable := parseLine "| VERB\n  | VERB \"comply\"" | throwError "stable condition syntax"
  let some newer := parseLine "| VERB retained_from .amendedlater\n  | VERB \"qualify\"" | throwError "new condition syntax"
  let some separator := parseLine "| CCONJ \" and \" through .enactedinitial => { explanation := \"Historical connector.\" }" | throwError "coordinator syntax"
  let some newerSeparator := parseLine "| CCONJ \" and \" retained_from .amendedlater => { explanation := \"Later connector.\" }" | throwError "new coordinator syntax"
  let some window := parseWindow "through .enactedinitial" | throwError "old window syntax"
  let some nextWindow := parseWindow "retained_from .amendedlater" | throwError "new window syntax"
  let actual (left connector right : Syntax) : Array (TSyntax `articleIndentedLine) :=
    #[⟨left⟩, ⟨connector⟩, ⟨right⟩]
  unless windowedConditionCoordinator (actual old separator stable) #[true,false,true] 1 ⟨window⟩ &&
      windowedConditionCoordinator (actual stable separator old) #[true,false,true] 1 ⟨window⟩ &&
      windowedConditionCoordinator (actual newer newerSeparator stable) #[true,false,true] 1 ⟨nextWindow⟩ &&
      !windowedConditionCoordinator (actual newer separator stable) #[true,false,true] 1 ⟨window⟩ &&
      !windowedConditionCoordinator (actual stable separator stable) #[true,false,true] 1 ⟨window⟩ &&
      !windowedConditionCoordinator (actual old separator stable) #[true,false,false] 1 ⟨window⟩ do
    throwError "a retained connective must match its actual adjacent condition operands"

-- A shared nominal choice supplies its entire actual logical plan to
-- each separately governed native norm. No collection projection name
-- or synthetic condition identity is needed to express that subject.
formalized_article sharedConditionFixture retained_from .enactedinitial where
  | S groupedSubject source 5 "1"
    | NOUN .nsubj
      | NOUN .any condition
        | NOUN "authority" => model authority : ObjectId := ⟨"fixture.shared.authority"⟩ => { explanation := "First possible actor class." }
        | CCONJ " or "
        | NOUN "person" .conj => model person : ObjectId := ⟨"fixture.shared.person"⟩ => { explanation := "Other possible actor class." }
    | VERB
      | VERB model prohibition
        | AUX " must not " .aux => model ban : NKind := .prohibition => { explanation := "Prohibition." }
        | VERB "force " => model force : ObjectId := ⟨"fixture.shared.force"⟩ => { explanation := "Actual governing predicate." }
        | NOUN "citizens" .obj => model citizens : ObjectId := ⟨"fixture.shared.citizens"⟩ => { explanation := "Actual target." }
      | PUNCT ", "
      | VERB .conj model duty
        | AUX "must " .aux => model requirement : NKind := .duty => { explanation := "Duty." }
        | VERB "protect " => model protect : ObjectId := ⟨"fixture.shared.protect"⟩ => { explanation := "Different governing predicate, same subject." }
        | NOUN "citizens" .obj => model protectees := groupedSubject.citizens => { explanation := "Same target, different source occurrence." }
    | PUNCT "."
  | S separatePredicates source 5 "2"
    | NOUN .nsubj condition holder
      | NOUN "holders" => model holder : ObjectId := ⟨"fixture.shared.holder"⟩ => { explanation := "Actual shared holder." }
    | VERB model firstRule
      | AUX " may " .aux => model firstKind : NKind := .permission => { explanation := "First independent legal predicate." }
      | VERB "read " => model read : ObjectId := ⟨"fixture.shared.read"⟩ => { explanation := "Actual action." }
      | NOUN "documents" .obj => model documents : ObjectId := ⟨"fixture.shared.documents"⟩ => { explanation := "Actual target." }
    | PUNCT "; "
    | VERB model secondRule
      | AUX "must " .aux => model secondKind : NKind := .duty => { explanation := "Second independent legal predicate." }
      | VERB "preserve " => model preserve : ObjectId := ⟨"fixture.shared.preserve"⟩ => { explanation := "Actual action." }
      | NOUN "documents" .obj => model preserved := separatePredicates.documents => { explanation := "Actual target of this action." }
    | PUNCT "."

  | S allSubject source 5 "3"
    | NOUN .nsubj
      | NOUN .all condition
        | NOUN "inspectors" => model inspectors : ObjectId := ⟨"fixture.shared.inspectors"⟩ => { explanation := "First required capacity." }
        | PUNCT ", "
        | NOUN "directors" .conj => model directors : ObjectId := ⟨"fixture.shared.directors"⟩ => { explanation := "Second required capacity." }
        | CCONJ " and "
        | NOUN "auditors" .conj => model auditors : ObjectId := ⟨"fixture.shared.auditors"⟩ => { explanation := "Third required capacity." }
    | VERB model firstRule
      | AUX " may " .aux => model firstKind : NKind := .permission => { explanation := "First independent norm." }
      | VERB "inspect " => model inspect : ObjectId := ⟨"fixture.shared.inspect"⟩ => { explanation := "Actual action." }
      | NOUN .obj condition item
        | NOUN "records" => model item : ObjectId := ⟨"fixture.shared.records"⟩ => { explanation := "Independent actual object requirement." }
    | PUNCT "; "
    | VERB model secondRule
      | AUX "must " .aux => model secondKind : NKind := .duty => { explanation := "Second independent norm." }
      | VERB "preserve " => model preserve : ObjectId := ⟨"fixture.shared.save"⟩ => { explanation := "Actual action." }
      | NOUN "records" .obj => model retained := allSubject.item => { explanation := "Target of this independent action." }
    | PUNCT "."

private def sharedRegistry := selectedRegistry sharedConditionFixture fun n =>
  if n == `groupedSubject then some (5,"1","authority or person must not force citizens, must protect citizens.")
  else if n == `separatePredicates then some (5,"2","holders may read documents; must preserve documents.")
  else if n == `allSubject then some (5,"3","inspectors, directors and auditors may inspect records; must preserve records.")
  else none

private def groupedChecks (edition : Edition) : Option Bool := do
  let db ← sharedRegistry
  let s ← (db.atEdition (sharedConditionFixture.key `groupedSubject) edition).toOption
  let first ← (query s `groupedSubject.prohibition).toOption
  let second ← (query s `groupedSubject.duty).toOption
  let force ← (query s `groupedSubject.force).toOption
  let protect ← (query s `groupedSubject.protect).toOption
  let f ← force.cursor.predication.toOption
  let p ← protect.cursor.predication.toOption
  let fp ← (first.cursor.predicationAssessment force.cursor).toOption
  let pp ← (second.cursor.predicationAssessment protect.cursor).toOption
  let keys := [`groupedSubject.authority,`groupedSubject.person]
  let person ← (query s `groupedSubject.person).toOption
  let changed ← certify (s.record.tree.rows.set person.id
    {person.node.row with grammar := {person.node.row.grammar with dependency := some .obj}})
  return f.subject.id == p.subject.id && f.modality == some .prohibition && p.modality == some .duty &&
    f.object.id != p.object.id && f.object.identity == p.object.identity &&
    fp.inputs == keys && pp.inputs == keys &&
    changed.index.text == s.record.tree.index.text && !validate s s.record.site changed.rows &&
    (first.cursor.predicationAssessment protect.cursor).toOption.isNone &&
    states.all (fun a => states.all fun b =>
      let facts := fun name => ((keys.zip [a,b]).lookup name).getD .undetermined
      (fp.evaluate facts).status == a.or b && (pp.evaluate facts).status == a.or b)

#guard [Edition.enactedinitial,.amendedlater].all fun e => groupedChecks e == some true

private def separateChecks (edition : Edition) : Option Bool := do
  let db ← sharedRegistry
  let s ← (db.atEdition (sharedConditionFixture.key `separatePredicates) edition).toOption
  let first ← (query s `separatePredicates.firstRule).toOption
  let second ← (query s `separatePredicates.secondRule).toOption
  let read ← (query s `separatePredicates.read).toOption
  let preserve ← (query s `separatePredicates.preserve).toOption
  let f ← read.cursor.predication.toOption
  let p ← preserve.cursor.predication.toOption
  let fp ← (first.cursor.predicationAssessment read.cursor).toOption
  let pp ← (second.cursor.predicationAssessment preserve.cursor).toOption
  let actor := f.subject
  let changed ← certify (s.record.tree.rows.set actor.id {actor.node.row with group := some .any})
  return f.subject.id == p.subject.id && f.modality == some .permission && p.modality == some .duty &&
    f.object.id != p.object.id && f.object.identity == p.object.identity &&
    fp.inputs == [`separatePredicates.holder] && pp.inputs == fp.inputs &&
    (fp.evaluate (fun _ => .established)).status == .established &&
    (pp.evaluate (fun _ => .undetermined)).status == .undetermined &&
    changed.index.text == s.record.tree.index.text && !validate s s.record.site changed.rows

#guard [Edition.enactedinitial,.amendedlater].all fun e => separateChecks e == some true

private def allChecks (edition : Edition) : Option Bool := do
  let db ← sharedRegistry
  let s ← (db.atEdition (sharedConditionFixture.key `allSubject) edition).toOption
  let first ← (query s `allSubject.firstRule).toOption
  let second ← (query s `allSubject.secondRule).toOption
  let inspect ← (query s `allSubject.inspect).toOption
  let preserve ← (query s `allSubject.preserve).toOption
  let f ← inspect.cursor.predication.toOption
  let p ← preserve.cursor.predication.toOption
  let fp ← (first.cursor.predicationAssessment inspect.cursor).toOption
  let pp ← (second.cursor.predicationAssessment preserve.cursor).toOption
  let shared := [`allSubject.inspectors,`allSubject.directors,`allSubject.auditors]
  let keys := shared ++ [`allSubject.item]
  let actor := f.subject
  let changed ← certify (s.record.tree.rows.set actor.id
    {actor.node.row with grammar := {actor.node.row.grammar with dependency := some .obj}})
  guard (fp.inputs == keys && pp.inputs == shared && f.subject.id == p.subject.id &&
    f.modality == some .permission && p.modality == some .duty &&
    changed.index.text == s.record.tree.index.text && !validate s s.record.site changed.rows)
  return states.all fun scope => states.all fun a => states.all fun b => states.all fun c =>
    states.all fun item =>
      let facts := fun name => ((keys.zip [a,b,c,item]).lookup name).getD .undetermined
      let answer := fp.evaluate facts
      let other := pp.evaluate facts
      scope.and answer.status == scope.and (((a.and b).and c).and item) &&
        answer.observations == keys.zip [a,b,c,item] &&
        other.status == (a.and b).and c && other.observations == shared.zip [a,b,c]

#guard [Edition.enactedinitial,.amendedlater].all fun e => allChecks e == some true

-- Actual omitted object source, not a synthetic extra word or actor.
-- The explicit link is necessary to settle an otherwise absent argument.
formalized_article omittedObjectFixture retained_from .enactedinitial where
  | S priorObject source 6 "1"
    | S .adjunction .advcl
      | VERB
        | VERB "install " => model install : ObjectId := ⟨"fixture.action.install"⟩
        | NOUN "outlet" .obj => model outlet : ObjectId := ⟨"fixture.outlet"⟩
    | PUNCT "; "
    | VERB
      | VERB "remove" => model remove : ObjectId := ⟨"fixture.action.remove"⟩ =>
          { argumentSources := [{role := .obj, target := `priorObject.outlet}] }
    | PUNCT "."
  | S laterObject source 6 "2"
    | S .adjunction .advcl
      | VERB
        | VERB "remove" => model remove : ObjectId := ⟨"fixture.action.remove"⟩ =>
            { argumentSources := [{role := .obj, target := `laterObject.outlet}] }
    | PUNCT "; "
    | VERB
      | VERB "install " => model install : ObjectId := ⟨"fixture.action.install"⟩
      | NOUN "outlet" .obj => model outlet : ObjectId := ⟨"fixture.outlet"⟩
    | PUNCT "."
  | S wrongRole source 6 "3"
    | S .adjunction .advcl
      | NOUN "outlet" .nsubj => model outlet : ObjectId := ⟨"fixture.outlet"⟩
      | VERB " opens" => model openAction : ObjectId := ⟨"fixture.action.open"⟩
    | PUNCT "; "
    | VERB "remove" => model remove : ObjectId := ⟨"fixture.action.remove"⟩ =>
        { argumentSources := [{role := .obj, target := `wrongRole.outlet}] }
    | PUNCT "."
  | S overtObject source 6 "4"
    | S .adjunction .advcl
      | VERB
        | VERB "install " => model install : ObjectId := ⟨"fixture.action.install"⟩
        | NOUN "outlet" .obj => model outlet : ObjectId := ⟨"fixture.outlet"⟩
    | PUNCT "; "
    | VERB
      | VERB "remove " => model remove : ObjectId := ⟨"fixture.action.remove"⟩ =>
          { argumentSources := [{role := .obj, target := `overtObject.outlet}] }
      | NOUN "another object" .obj => model other : ObjectId := ⟨"fixture.other"⟩
    | PUNCT "."

  | S nestedCondition source 6 "5"
    | S .adjunction .advcl
      | VERB
        | VERB "install " => model install : ObjectId := ⟨"fixture.action.install"⟩
        | NOUN "outlet" .obj => model outlet : ObjectId := ⟨"fixture.outlet"⟩
    | PUNCT "; "
    | VERB .not
      | ADV "not " .advmod
      | VERB condition remove
        | VERB "remove" => model remove : ObjectId := ⟨"fixture.action.remove"⟩ =>
            { argumentSources := [{role := .obj, target := `nestedCondition.outlet}] }
    | PUNCT "."

private def omittedObjectRegistry := selectedRegistry omittedObjectFixture fun n =>
  if n == `priorObject then some (6,"1","install outlet; remove.")
  else if n == `laterObject then some (6,"2","remove; install outlet.")
  else if n == `wrongRole then some (6,"3","outlet opens; remove.")
  else if n == `overtObject then some (6,"4","install outlet; remove another object.")
  else if n == `nestedCondition then some (6,"5","install outlet; not remove.")
  else none

private def omittedObjectChecks (edition : Edition) : Option Bool := do
  let db ← omittedObjectRegistry
  let s ← (db.atEdition (omittedObjectFixture.key `priorObject) edition).toOption
  let verb ← (query s `priorObject.remove).toOption
  let target ← (query s `priorObject.outlet).toOption
  let frame ← (verb.cursor.predicateContentFor none).toOption
  let some resolved ← frame.sourceObject.toOption | none
  let [bound] ← frame.targets.toOption | none
  guard (frame.object.isNone && resolved.id == target.id &&
    bound.head.id == target.id && bound.frame.predicate.id == verb.id &&
    (s.auditLocal).isOk)
  return [`laterObject,`wrongRole,`overtObject].all fun owner =>
    ((do
      let bad ← (db.atEdition (omittedObjectFixture.key owner) edition).toOption
      let remove ← (query bad (owner ++ `remove)).toOption
      let action ← (remove.cursor.predicateContentFor none).toOption
      return action.sourceObject.toOption.isNone && !bad.auditLocal.isOk) : Option Bool) == some true

#guard [Edition.enactedinitial,.amendedlater].all fun edition => omittedObjectChecks edition == some true

private def nestedConditionChecks (edition : Edition) : Option Bool := do
  let db ← omittedObjectRegistry
  let s ← (db.atEdition (omittedObjectFixture.key `nestedCondition) edition).toOption
  let root ← (query s `nestedCondition).toOption
  let remove ← (query s `nestedCondition.remove).toOption
  let outlet ← (query s `nestedCondition.outlet).toOption
  let person : ObjectId := ⟨"hypothetical:case-person"⟩
  let demands ← (root.locatedConditionDemands (1 : Nat) person).toOption
  let [(_,key)] := demands.demands | none
  let .qualifiedCondition actual predicate target _ := key.role | none
  return actual == person && predicate.occurrence == remove.id &&
    target.occurrence == outlet.id &&
    demands.evaluate .established [(key,.established)] == .negated &&
    demands.evaluate .established [(key,.negated)] == .established &&
    demands.evaluate .established [] == .undetermined &&
    demands.evaluate .established [({key with instanceId := 2},.negated)] == .undetermined

#guard [Edition.enactedinitial,.amendedlater].all fun edition => nestedConditionChecks edition == some true

-- An externally specified deadline is tied to the actual command clause.
-- No dates or factual order are implied by these lexical markers.
formalized_article orderDeadlineFixture retained_from .enactedinitial where
  | S priorDeadline source 7 "1"
    | VERB
      | VERB "order " => model order : ObjectId := ⟨"fixture.action.order"⟩
      | VERB .xcomp
        | ADV "within time " .advmod as deadline,
            { deadlineSource := .specifiedBy `priorDeadline.order }
        | VERB "act" => model act : ObjectId := ⟨"fixture.action.act"⟩
    | PUNCT "; "
    | VERB
      | ADV "overdue " .advmod as late,
          { deadlineSource := .expiredFrom `priorDeadline.deadline }
      | VERB "enforce" => model enforce : ObjectId := ⟨"fixture.action.enforce"⟩
    | PUNCT "."
  | S laterDeadline source 7 "2"
    | VERB
      | ADV "overdue " .advmod as late,
          { deadlineSource := .expiredFrom `laterDeadline.deadline }
      | VERB "enforce" => model enforce : ObjectId := ⟨"fixture.action.enforce"⟩
    | PUNCT "; "
    | VERB
      | VERB "order " => model order : ObjectId := ⟨"fixture.action.order"⟩
      | VERB .xcomp
        | ADV "within time " .advmod as deadline,
            { deadlineSource := .specifiedBy `laterDeadline.order }
        | VERB "act" => model act : ObjectId := ⟨"fixture.action.act"⟩
    | PUNCT "."
  | S wrongGovernor source 7 "3"
    | VERB
      | VERB "order " => model order : ObjectId := ⟨"fixture.action.order"⟩
      | VERB .xcomp
        | VERB "act" => model act : ObjectId := ⟨"fixture.action.act"⟩
    | PUNCT "; "
    | VERB
      | ADV "within time " .advmod as deadline,
          { deadlineSource := .specifiedBy `wrongGovernor.order }
      | VERB "enforce" => model enforce : ObjectId := ⟨"fixture.action.enforce"⟩
    | PUNCT "."

  | S localOnlyDeadline source 7 "4"
    | VERB
      | VERB "order " => model order : ObjectId := ⟨"fixture.action.order"⟩
      | VERB .xcomp
        | VERB
          | ADV "within time " .advmod as deadline,
              { deadlineSource := .specifiedBy `localOnlyDeadline.order }
          | VERB "act" => model act : ObjectId := ⟨"fixture.action.act"⟩
        | CCONJ " and "
        | VERB .conj
          | VERB "restore" => model restore : ObjectId := ⟨"fixture.action.restore"⟩
    | PUNCT "."

private def orderDeadlineRegistry := selectedRegistry orderDeadlineFixture fun n =>
  if n == `priorDeadline then some (7,"1","order within time act; overdue enforce.")
  else if n == `laterDeadline then some (7,"2","overdue enforce; order within time act.")
  else if n == `wrongGovernor then some (7,"3","order act; within time enforce.")
  else if n == `localOnlyDeadline then some (7,"4","order within time act and restore.")
  else none

private def orderDeadlineChecks (edition : Edition) : Option Bool := do
  let db ← orderDeadlineRegistry
  let s ← (db.atEdition (orderDeadlineFixture.key `priorDeadline) edition).toOption
  let order ← (query s `priorDeadline.order).toOption
  let deadline ← (query s `priorDeadline.deadline).toOption
  let late ← (query s `priorDeadline.late).toOption
  let source ← deadline.cursor.specifiedDeadline.toOption
  let expiry ← late.cursor.expiredDeadline.toOption
  guard (source.governor.id == order.id && source.marker.id == deadline.id &&
    expiry.source.governor.id == order.id && expiry.source.marker.id == deadline.id &&
    expiry.marker.id == late.id && source.content.id < late.id && s.auditLocal.isOk)
  let bad ← (db.atEdition (orderDeadlineFixture.key `laterDeadline) edition).toOption
  let badLate ← (query bad `laterDeadline.late).toOption
  let unrelated ← (db.atEdition (orderDeadlineFixture.key `wrongGovernor) edition).toOption
  let badDeadline ← (query unrelated `wrongGovernor.deadline).toOption
  let localOnly ← (db.atEdition (orderDeadlineFixture.key `localOnlyDeadline) edition).toOption
  let wrongScope ← (query localOnly `localOnlyDeadline.deadline).toOption
  return badLate.cursor.expiredDeadline.toOption.isNone && !bad.auditLocal.isOk &&
    badDeadline.cursor.specifiedDeadline.toOption.isNone && !unrelated.auditLocal.isOk &&
    wrongScope.cursor.specifiedDeadline.toOption.isNone && !localOnly.auditLocal.isOk

#guard [Edition.enactedinitial,.amendedlater].all fun edition => orderDeadlineChecks edition == some true

private def deadlineEvidenceChecks (edition : Edition) : Option Bool := do
  let db ← orderDeadlineRegistry
  let s ← (db.atEdition (orderDeadlineFixture.key `priorDeadline) edition).toOption
  let late ← (query s `priorDeadline.late).toOption
  let expiry ← late.cursor.expiredDeadline.toOption
  let order : DeadlineOrderInstance :=
    ⟨⟨⟨"hypothetical:order"⟩,⟨2027,1,1⟩⟩,⟨"hypothetical:recipient"⟩,⟨"hypothetical:matter"⟩⟩
  let key ← (expiry.dateKey order).toOption
  let day : CnLaw.TimePeriod.Ymd := ⟨2027,1,10⟩
  let dates := [(key,day)]
  let observation := fun date minutes =>
    ({event := date, schedule := fun _ => .unknown, clock := minutes} : NodeCompetition.DeadlineObservation)
  let after := observation ⟨2027,1,11⟩ none
  let before := observation ⟨2027,1,9⟩ none
  let same := observation day none
  let clockBefore := observation day (some (1000,1200))
  let clockAfter := observation day (some (1300,1200))
  let wrongOrder := {order with order := {order.order with event := ⟨"hypothetical:other-order"⟩}}
  let wrongRecipient := {order with recipient := ⟨"hypothetical:other-recipient"⟩}
  let wrongMatter := {order with matter := ⟨"hypothetical:other-matter"⟩}
  let status := fun order observation dates => (expiry.overdueStatus order observation dates).toOption
  return status order after dates == some .established &&
    status order before dates == some .negated &&
    status order same dates == some .undetermined &&
    status order clockBefore dates == some .negated &&
    status order clockAfter dates == some .established &&
    status order after [] == some .undetermined &&
    status order after [(key,day),(key,⟨2027,1,12⟩)] == some .undetermined &&
    [wrongOrder,wrongRecipient,wrongMatter].all fun other =>
      status other after dates == some .undetermined

#guard [Edition.enactedinitial,.amendedlater].all fun edition => deadlineEvidenceChecks edition == some true


-- A source period, unlike an externally set deadline, has its own actual
-- typed duration and earlier reference situation. All labels below are
-- synthetic, not evidence about the law or the concrete case.
formalized_article finitePeriodFixture retained_from .enactedinitial where
  | S period source 8 "1"
    | S
      | NOUN "Applicant" .nsubj => model applicant : ObjectRef :=
          (.category ⟨"fixture.role"⟩ ⟨"fixture.applicant"⟩)
      | VERB
        | AUX " must " .aux => model duty : NKind := .duty
        | ADP .adjunction .obl as periodScope
          | ADP "within "
          | NOUN .obl
            | S .adjunction .advcl
              | VERB "knowing " => model knowing : ObjectId := ⟨"fixture.know"⟩
              | NOUN "notice " .obj => model notice : ObjectId := ⟨"fixture.notice"⟩
              | PART "after " .mark => model afterNotice : Tense.Connective.Relation := .after
            | NOUN
              | NUM "three " .nummod => model count : Nat := 3
              | NOUN "days " => model unit : CnLaw.Quantitative.Unit := .calendarDay
            | ADP "inclusive " .case => model bound : NumericComparison true true := .le
        | VERB "file" => model file : ObjectId := ⟨"fixture.file"⟩
    | PUNCT "; "
    | S .conj
      | VERB
        | S .conditional
          | VERB condition
            | VERB "expires " .advmod as expiry, { deadlineSource := .expiredFrom `period.periodScope }
            | ADV "not " .advmod => model negation : SourceOperation := .negation
            | VERB "filed" => model filed := period.file
          | PART " when" .mark
        | PUNCT ", "
        | VERB "deemed" => model effect : NKind := .effect
    | PUNCT "."

private def periodRegistryFor (article : Input) := selectedRegistry article fun name =>
  if name == `period then some (8,"1","Applicant must within knowing notice after three days inclusive file; expires not filed when, deemed.")
  else none

private def periodExpiryChecks (edition : Edition) : Option Bool := do
  let db ← periodRegistryFor finitePeriodFixture
  let s ← (db.atEdition (finitePeriodFixture.key `period) edition).toOption
  let expiry ← (query s `period.expiry).toOption
  let scope ← (query s `period.periodScope).toOption
  let result ← expiry.cursor.expiredPeriodSource.toOption
  guard (result.scope.id == scope.id && result.measure.amount == 3 &&
    result.holderRef == (.category ⟨"fixture.role"⟩ ⟨"fixture.applicant"⟩ : ObjectRef) &&
    expiry.cursor.expiredDeadline.toOption.isNone && s.auditLocal.isOk)
  let mutate := fun (target : Lean.Name) =>
    {finitePeriodFixture with sentences := finitePeriodFixture.sentences.map fun sentence =>
      {sentence with rows := sentence.rows.map fun row =>
        if row.row.grammar.details.deadlineSource.isSome then
          {row with row := {row.row with grammar := {row.row.grammar with
            details := {row.row.grammar.details with deadlineSource := some (.expiredFrom target)}}}}
        else row}}
  -- Same actual source and edition, but the wrong earlier lexical
  -- predicate or the expiry itself cannot supply the time period.
  let reject := fun target => (show Option Bool from do
    let changed : Input := mutate target
    let db ← periodRegistryFor changed
    let s ← (db.atEdition (changed.key `period) edition).toOption
    let marker ← (query s `period.expiry).toOption
    return marker.cursor.expiredPeriodSource.toOption.isNone &&
      marker.cursor.expiredDeadline.toOption.isNone && !s.auditLocal.isOk)
  return reject `period.file == some true && reject `period.expiry == some true

#guard [Edition.enactedinitial,.amendedlater].all fun edition => periodExpiryChecks edition == some true


-- All actual new attachment variants (including deliberately invalid source
-- references) survive the common typed packet unchanged. The guards above
-- distinguish valid and invalid geometry before any evidentiary judgment.
open CnLaw.Syntax.Static.Artifact in
private def attachmentPacketChecks : Option Bool := do
  let articles := [omittedObjectFixture,orderDeadlineFixture]
  let packet ← (Packet.fromArticles "native-mixed-condition-inputs" articleOrdinals
    editionFamily.reference? articles).toOption
  let wire := encode packet
  let checked ← (verify (64*1024*1024) packet wire).toOption
  let decoded ← (checked.decoded.toArticles "native-mixed-condition-inputs"
    articleOrdinals editionFamily.reference?).toOption
  return agrees checked.decoded packet &&
    decoded.map ArticleData.ofArticle == articles.map ArticleData.ofArticle

#guard attachmentPacketChecks == some true


-- Two distinct items of one actual commanded clause are observed under
-- the same order event, not as two completed acts or a manufactured subject.
formalized_article governedContentFixture retained_from .enactedinitial where
  | S command source 8 "1"
    | VERB
      | ADP .adjunction .obl
        | ADP "by " => model issuerRole : ArgumentStructure.ThetaRole := .agent
        | NOUN "agency " .obl => model agency : ObjectId := ⟨"fixture.agency"⟩
      | VERB "orders " => model order : ObjectId := ⟨"fixture.action.order"⟩
      | VERB .xcomp
        | VERB
          | VERB "remove " => model remove : ObjectId := ⟨"fixture.action.remove"⟩
          | NOUN "outlet" .obj => model outlet : ObjectId := ⟨"fixture.outlet"⟩
        | CCONJ " and "
        | VERB .conj
          | VERB "restore " => model restore : ObjectId := ⟨"fixture.action.restore"⟩
          | NOUN "state" .obj => model formerState : ObjectId := ⟨"fixture.formerState"⟩
    | PUNCT "."

private def governedContentRegistry := selectedRegistry governedContentFixture fun n =>
  if n == `command then some (8,"1","by agency orders remove outlet and restore state.") else none

private def governedContentChecks (edition : Edition) : Option Bool := do
  let db ← governedContentRegistry
  let s ← (db.atEdition (governedContentFixture.key `command) edition).toOption
  let order ← (query s `command.order).toOption
  let agency ← (query s `command.agency).toOption
  let remove ← (query s `command.remove).toOption
  let restore ← (query s `command.restore).toOption
  let outlet ← (query s `command.outlet).toOption
  let state ← (query s `command.formerState).toOption
  let frame ← (order.cursor.predicateContentFor none).toOption
  let issuer : ObjectId := ⟨"hypothetical:issuer"⟩
  let recipient : ObjectId := ⟨"hypothetical:recipient"⟩
  let keys ← (frame.clausalGovernanceDemands .xcomp (1 : Nat) issuer recipient).toOption
  let [first,second] := keys | none
  let .clauseObservation a _ _ (some ag) := first.role | none
  let .clauseObservation b _ _ (some bg) := second.role | none
  guard (ag == bg && ag.governor.occurrence == order.id && ag.participant.occurrence == agency.id &&
    ag.role == .xcomp && ag.participantRole == .thematic .agent && ag.concreteParticipant == issuer &&
    ag.concreteRecipient == recipient && a.subject.isNone && b.subject.isNone &&
    a.predicate.occurrence == remove.id && b.predicate.occurrence == restore.id &&
    a.object.any (·.occurrence == outlet.id) && b.object.any (·.occurrence == state.id))
  let truth := [(first,.established),(second,.established)]
  let wrongEvent ← (frame.clausalGovernanceDemands .xcomp (2 : Nat) issuer recipient).toOption
  let wrongActor ← (frame.clausalGovernanceDemands .xcomp (1 : Nat) ⟨"hypothetical:other-issuer"⟩ recipient).toOption
  let wrongRecipient ← (frame.clausalGovernanceDemands .xcomp (1 : Nat) issuer ⟨"hypothetical:other-recipient"⟩).toOption
  return FactStatus.all (keys.map (·.read truth)) == .established &&
    FactStatus.all (keys.map (·.read [(first,.established)])) == .undetermined &&
    FactStatus.all (keys.map (·.read [(first,.established),(second,.negated)])) == .negated &&
    [wrongEvent,wrongActor,wrongRecipient].all fun wrong =>
      wrong.length == 2 && wrong.all fun key => key.read truth == .undetermined

#guard [Edition.enactedinitial,.amendedlater].all fun edition => governedContentChecks edition == some true


-- Actual locative attachment and the predicate it qualifies are distinct
-- independently observed operands. This synthetic case is not legal advice.
formalized_article locatedActionFixture retained_from .enactedinitial where
  | S located source 9 "1"
    | VERB .all
      | ADP .adjunction .obl condition place
        | ADP "in ", { relationSlot := .participant ⟨"role.location"⟩ }
        | NOUN "area " .obl => model place : ObjectId := ⟨"fixture.area"⟩
      | VERB condition install
        | VERB "install " => model install : ObjectId := ⟨"fixture.action.install"⟩
        | NOUN "outlet" .obj => model outlet : ObjectId := ⟨"fixture.outlet"⟩
    | PUNCT "."

private def locatedActionRegistry := selectedRegistry locatedActionFixture fun n =>
  if n == `located then some (9,"1","in area install outlet.") else none

private def locatedActionChecks (edition : Edition) : Option Bool := do
  let db ← locatedActionRegistry
  let s ← (db.atEdition (locatedActionFixture.key `located) edition).toOption
  let root ← (query s `located).toOption
  let place ← (query s `located.place).toOption
  let install ← (query s `located.install).toOption
  let outlet ← (query s `located.outlet).toOption
  let actor : ObjectId := ⟨"hypothetical:actor"⟩
  let demands ← (root.locatedConditionDemands (1 : Nat) actor).toOption
  let [(p,location),(i,conduct)] := demands.demands | none
  let .adjunctObservation frame whereAt := location.role | none
  let .qualifiedCondition person predicate target _ := conduct.role | none
  guard (p == `located.place && i == `located.install &&
    frame.subject.isNone && frame.predicate == predicate && frame.target == target &&
    frame.predicate.occurrence == install.id && frame.target.occurrence == outlet.id &&
    whereAt.meaning == .namedRole ⟨"role.location"⟩ && whereAt.nominal.occurrence == place.id &&
    whereAt.caseActor == some actor && person == actor)
  let wrongActor := { location with
    role := .adjunctObservation frame {whereAt with caseActor := some ⟨"hypothetical:other-actor"⟩} }
  let wrongObject := { location with
    role := .adjunctObservation {frame with target := {frame.target with identity := ⟨"fixture.other-outlet"⟩}} whereAt }
  guard (demands.evaluate .established [(wrongActor,.established),(conduct,.established)] == .undetermined &&
    demands.evaluate .established [(wrongObject,.established),(conduct,.established)] == .undetermined &&
    demands.evaluate .established [({location with instanceId := 2},.established),(conduct,.established)] ==
      .undetermined)
  return states.all fun a => states.all fun b =>
    demands.evaluate .established [(location,a),(conduct,b)] == a.and b

#guard [Edition.enactedinitial,.amendedlater].all fun e => locatedActionChecks e == some true


-- An entirely hypothetical multi-event condition: prior installation,
-- subsequent two-item issuance, specified deadline and later completion
-- observations. The original source group, not the evidence adapter,
-- determines each alternative's conjunction/disjunction.
formalized_article scopedGroupingFixture retained_from .enactedinitial where
  | S scopedCase source 10 "1"
    | S .all
      | VERB .all
        | ADP .adjunction .obl condition place
          | ADP "in ", { relationSlot := .participant ⟨"role.location"⟩ }
          | NOUN "area " .obl => model place : ObjectId := ⟨"fixture.area"⟩
        | VERB condition install
          | VERB "install " => model install : ObjectId := ⟨"fixture.action.install"⟩
          | NOUN "outlet" .obj => model outlet : ObjectId := ⟨"fixture.outlet"⟩
      | PUNCT "; "
      | VERB as orderFrame condition order
        | ADP .adjunction .obl
          | ADP "by " => model issuerRole : ArgumentStructure.ThetaRole := .agent
          | NOUN "agency " .obl => model agency : ObjectId := ⟨"fixture.agency"⟩
        | VERB "order " => model order : ObjectId := ⟨"fixture.action.order"⟩
        | VERB .xcomp
          | ADV "within time " .advmod as deadline,
              { deadlineSource := .specifiedBy `scopedCase.order }
          | VERB
            | VERB "remove" => model orderedRemoval : ObjectId := ⟨"fixture.action.remove"⟩ =>
                { argumentSources := [{role := .obj, target := `scopedCase.outlet}] }
          | CCONJ " and "
          | VERB .conj
            | VERB "restore " => model orderedRestoration : ObjectId := ⟨"fixture.action.restore"⟩
            | NOUN "state" .obj => model formerState : ObjectId := ⟨"fixture.formerState"⟩
      | PUNCT "; "
      | ADV .advmod condition late
        | ADV "overdue " .advmod as late,
            { deadlineSource := .expiredFrom `scopedCase.deadline }
      | VERB .all as omission,
          { interpretations :=
              { alternatives :=
                  [{key := `both, program := .grouping `scopedCase.omission .all [.literal]
                      "Both omissions" "Hypothetical, unverified."},
                   {key := `either, program := .grouping `scopedCase.omission .any [.systematic]
                      "Either omission" "Hypothetical, unverified."}]
                window := .retainedFrom .enactedinitial } }
        | VERB .not
          | ADV "not " .advmod
          | VERB condition removal
            | VERB "remove" => model removal : ObjectId := ⟨"fixture.action.remove"⟩ =>
                { argumentSources := [{role := .obj, target := `scopedCase.outlet}] }
        | CCONJ " and "
        | VERB .conj .not
          | ADV "not " .advmod
          | VERB condition restoration
            | VERB "restore " => model restoration : ObjectId := ⟨"fixture.action.restore"⟩
            | NOUN "state" .obj => model laterState : ObjectId := ⟨"fixture.formerState"⟩
    | PUNCT "."

private def scopedGroupingRegistryFor (article : Input) := selectedRegistry article fun n =>
  if n == `scopedCase then some (10,"1","in area install outlet; by agency order within time remove and restore state; overdue not remove and not restore state.") else none

private def scopedGroupingRegistry := scopedGroupingRegistryFor scopedGroupingFixture

-- The omitted direct object of an actual embedded complement uses the
-- very same audited source as its independent governance observation.
private def embeddedArgumentAuditChecks (edition : Edition) : Option Bool := do
  let db ← scopedGroupingRegistry
  let s ← (db.atEdition (scopedGroupingFixture.key `scopedCase) edition).toOption
  let order ← (query s `scopedCase.order).toOption
  let removal ← (query s `scopedCase.orderedRemoval).toOption
  let outlet ← (query s `scopedCase.outlet).toOption
  let frames ← (order.cursor.embeddedComplement .xcomp).toOption
  let [actual] := frames.filter (·.predicate.id == removal.id) | none
  let some target ← actual.sourceObject.toOption | none
  guard (actual.object.isNone && target.id == outlet.id &&
    removal.cursor.auditArgumentSource.isOk && s.auditLocal.isOk)
  let reject := fun wrong => (show Option Bool from do
    let sentences := scopedGroupingFixture.sentences.map fun sentence =>
      let rows := sentence.rows.map fun row =>
        if row.row.names.contains `scopedCase.orderedRemoval then
          let details := { row.row.grammar.details with
            argumentSources := [{role := .obj,target := wrong}] }
          let grammar := { row.row.grammar with details }
          { row with row := { row.row with grammar } }
        else row
      { sentence with rows }
    let changed : Input := { scopedGroupingFixture with sentences }
    let db ← scopedGroupingRegistryFor changed
    let bad ← (db.atEdition (changed.key `scopedCase) edition).toOption
    let order ← (query bad `scopedCase.order).toOption
    let removal ← (query bad `scopedCase.orderedRemoval).toOption
    let frames ← (order.cursor.embeddedComplement .xcomp).toOption
    let [actual] := frames.filter (·.predicate.id == removal.id) | none
    return !actual.sourceObject.isOk && !removal.cursor.auditArgumentSource.isOk &&
      !bad.auditLocal.isOk)
  return [`scopedCase.agency,`scopedCase.formerState,`scopedCase.orderedRemoval].all
    fun wrong => reject wrong == some true

#guard [Edition.enactedinitial,.amendedlater].all fun e =>
  embeddedArgumentAuditChecks e == some true

open CnLaw.TimePeriod in
private def scopedGroupingChecks : Option Bool := do
  let db ← scopedGroupingRegistry
  let s ← (db.atEdition (scopedGroupingFixture.key `scopedCase) .amendedlater).toOption
  let root ← (query s `scopedCase).toOption
  let anchor ← (query s `scopedCase.omission).toOption
  let group ← (root.declaredGroupingPlans anchor).toOption
  let install ← (query s `scopedCase.install).toOption
  let order ← (query s `scopedCase.order).toOption
  let issuer ← (query s `scopedCase.agency).toOption
  let removal ← (query s `scopedCase.removal).toOption
  let restoration ← (query s `scopedCase.restoration).toOption
  let outlet ← (query s `scopedCase.outlet).toOption
  let assessed : Ymd := ⟨2027,1,11⟩
  let context : SourceCaseContext Ymd := {
    site := s.record.site
    assessment := ⟨⟨"hypothetical:assessment"⟩,assessed⟩
    person := ⟨"hypothetical:subject"⟩
    matter := ⟨"hypothetical:outlet"⟩
    events := [⟨install.id,⟨⟨"hypothetical:install"⟩,⟨2027,1,1⟩⟩⟩,
      ⟨order.id,⟨⟨"hypothetical:order"⟩,⟨2027,1,2⟩⟩⟩,
      ⟨removal.id,⟨⟨"hypothetical:removal-state"⟩,assessed⟩⟩,
      ⟨restoration.id,⟨⟨"hypothetical:restoration-state"⟩,assessed⟩⟩]
    participants := [⟨issuer.id,⟨"hypothetical:issuer"⟩⟩] }
  let observation : NodeCompetition.DeadlineObservation :=
    {event := assessed, schedule := fun _ => .unknown, clock := none}
  let empty ← (group.prepareScopedCase context [] observation []).toOption
  let evidence ← empty.scopedEvidence
  let [due] := evidence.dateDemands | none
  let keys := evidence.observationDemands
  guard (keys.length == 6 && keys.all (fun k =>
    k.instanceId.person == context.person && k.instanceId.matter == context.matter) &&
    keys.any (fun key => match key.role with
      | .adjunctObservation frame _ => frame.predicate.occurrence == install.id &&
          frame.target.occurrence == outlet.id && key.instanceId.event.event == ⟨"hypothetical:install"⟩
      | _ => false) &&
    (keys.filter (fun key => match key.role with
      | .clauseObservation _ _ _ (some governance) => governance.governor.occurrence == order.id &&
          governance.participant.occurrence == issuer.id && key.instanceId.event.event == ⟨"hypothetical:order"⟩
      | _ => false)).length == 2)
  let facts := fun a b => keys.map fun key =>
    (key,match key.role with
      | .qualifiedCondition _ predicate .. =>
          if predicate.occurrence == removal.id then a
          else if predicate.occurrence == restoration.id then b
          else .established
      | _ => .established)
  let dates := [(due,(⟨2027,1,10⟩ : Ymd))]
  let same := fun context facts dates => (group.prepareScopedCase context facts observation dates).toOption
  let truth ← same context (facts .established .negated) dates
  let missing ← same context (facts .established .negated) []
  let missingOrder ← same {context with events := context.events.filter (·.occurrence != order.id)}
    (facts .established .negated) dates
  let otherMatter ← same {context with matter := ⟨"hypothetical:other-outlet"⟩}
    (facts .established .negated) dates
  let otherIssuer ← same {context with participants := [⟨issuer.id,⟨"hypothetical:other-issuer"⟩⟩]}
    (facts .established .negated) dates
  let extraEvent := {context with events := context.events ++ [⟨root.id,context.assessment⟩]}
  let duplicate := {context with events := context.events ++ context.events}
  let contradictory := {context with events := context.events.map (fun row =>
    if row.occurrence == restoration.id then
      {row with event := {row.event with event := ⟨"hypothetical:order"⟩}}
    else row)}
  let opposite := [(`both,FactStatus.negated),(`either,.established)]
  let unresolved := [(`both,FactStatus.negated),(`either,.undetermined)]
  guard (truth.statuses == opposite && missing.statuses == unresolved &&
    missingOrder.statuses == unresolved && otherIssuer.statuses == unresolved &&
    otherMatter.statuses.all (·.2 == .undetermined) &&
    (same extraEvent (facts .established .negated) dates).isNone &&
    (same duplicate (facts .established .negated) dates).isNone &&
    (same contradictory (facts .established .negated) dates).isNone)
  let windows := articlePreparedWindows.windowIndex articleOrdinals.editions
  let clock : TemporalValidity.EditionClock Ymd := {legalDay := Ymd.toDay}
  let certified := group.certificates windows clock [(truth,assessed)]
  guard (certified.size == 1 && (group.certificates windows clock [(missing,assessed)]).isEmpty)
  return states.all fun a => states.all fun b =>
    ((same context (facts a b) dates).map (·.statuses)) ==
      some [(`both,a.not.and b.not),(`either,a.not.or b.not)]

#guard scopedGroupingChecks == some true

end NativeMixedConditionInputs


open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization

namespace ObservedGeometryChecks
private def a : Lean.Name := .mkSimple "a"
private def b : Lean.Name := .mkSimple "b"
private def left : ObjectId := ⟨"geometry.left"⟩
private def right : ObjectId := ⟨"geometry.right"⟩
private def scalar : List GornAddress × List ConditionOperandGeometry :=
  ([], [(a, some left, []), (b, some right, [])])

-- Missing and duplicate are structural failures even if supplied unknown.
#guard (resolveConditionGeometry scalar [(a,FactStatus.undetermined),(a,.established)]).isNone
#guard (resolveConditionGeometry scalar [(Lean.Name.mkSimple "absent",FactStatus.undetermined)]).isNone
#guard (resolveConditionGeometry ([],[(a,some left,[]),(a,some right,[])])
  [(a,FactStatus.undetermined)]).isNone

-- Independent arbitrary actual values, including unknown, survive slot decoding.
#guard (resolveConditionGeometry scalar [(a,FactStatus.undetermined),(b,.negated)] >>= fun bindings =>
  observedConditionSlotsOfBindings bindings >>= ObservedConditionInput.fromSlots false) ==
  (some (.undetermined,.negated) : Option (FactStatus × FactStatus))

-- Shared group preserves complete source order; partial or reordered invalid.
private def shared : GornAddress := ⟨[0]⟩
private def collection : List GornAddress × List ConditionOperandGeometry :=
  ([shared],[(a,some left,[shared]),(b,some right,[shared])])
#guard (resolveConditionGeometry collection [(a,FactStatus.undetermined)]).isNone
#guard (resolveConditionGeometry collection [(b,FactStatus.established),(a,.negated)]).isNone
#guard (resolveConditionGeometry collection [(a,FactStatus.undetermined),(b,.negated)] >>= fun bindings =>
  observedConditionSlotsOfBindings bindings >>= ObservedConditionInput.fromSlots false).any
  (fun (read : ObjectId → FactStatus) => read left == .undetermined && read right == .negated)
end ObservedGeometryChecks

namespace ExplicitSubjectClauseCondition
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open AuthoringFixtureSupport
edition_family for registered "fixture.explicit-subject-condition" titled "Explicit subject condition" where
  enacted ("initial",20260101)

formalized_article sample retained_from .enactedinitial where
  | S authorization source 1 "1"
    | NOUN "applicant" .nsubj => model applicant : ObjectRef :=
        (.category ⟨"fixture.actor.system"⟩ ⟨"fixture.actor.applicant"⟩)
    | S .adjunction .advcl condition
      | ADP "by"
      | PROPN "board" .nsubj => model board : ObjectId := ⟨"fixture.board"⟩
      | VERB "accept" => model approval : ObjectId := ⟨"fixture.approve"⟩
    | VERB
      | AUX "may" .aux => model mode : NKind := .permission
      | VERB "issue" => model issue : ObjectId := ⟨"fixture.issue"⟩
      | NOUN "permit" .obj => model document : ObjectId := ⟨"fixture.permit"⟩

private def check : Bool := (show Option Bool from do
  let provision := sample.key `authorization
  let db ← archive [sample] editionFamily.reference? [.enactedinitial]
    (fun k _ => if k == provision then some (1,"1","applicantbyboardacceptmayissuepermit") else none)
  let s ← (db.atEdition provision .enactedinitial).toOption
  let root ← (query s `authorization).toOption
  let board ← field s `authorization.board
  let approval ← field s `authorization.approval
  let issue ← field s `authorization.issue
  let person := oid "case.applicant"
  let plan ← (root.locatedConditionDemands (0 : Nat) person).toOption
  let [(name,key)] := plan.demands | none
  let .clauseObservation clause qualifiers objectQualifiers (some governance) := key.role | none
  guard (name == `authorization.approval && clause.predicate.occurrence == approval.id &&
    clause.predicate.identity == some (oid "approve") && clause.object.isNone &&
    clause.subject == some ⟨board.id,oid "board"⟩ &&
    qualifiers.isEmpty && objectQualifiers.isEmpty &&
    governance.governor.occurrence == issue.id && governance.role == .advcl &&
    governance.participantRole == .grammaticalSubject &&
    governance.participant == ⟨board.id,.object (oid "board")⟩ &&
    governance.concreteParticipant == oid "board" &&
    governance.concreteRecipient == person)
  let occurrence : DatedOccurrenceKey Nat := ⟨oid "case.request",0⟩
  let context : SourceCaseContext Nat := {
    site := s.record.site
    assessment := occurrence
    person := person
    matter := oid "case.matter"
    events := [⟨approval.id,occurrence⟩]
    participants := [⟨board.id,oid "board"⟩] }
  let located ← root.conditionPlan.toOption
  let program ← (located.prepareScopedOrdinary root.cursor context []).toOption
  let facts : Observations (ScopedObservationInstance Nat) :=
    program.reads.flatMap (fun row => row.2.observations.map fun item => (item,.established))
  let correct ← (located.prepareScopedOrdinary root.cursor context facts).toOption
  let wrongAuthority ← (located.prepareScopedOrdinary root.cursor
    {context with participants := [⟨board.id,oid "other.board"⟩]} facts).toOption
  let missingAuthority ← (located.prepareScopedOrdinary root.cursor
    {context with participants := []} facts).toOption
  guard ((context.checkRoster program.eventSources program.participantSources).isOk &&
    program.evaluate .established == .undetermined &&
    correct.evaluate .established == .established &&
    wrongAuthority.evaluate .established == .negated &&
    missingAuthority.evaluate .established == .undetermined)
  let wrongRole := FactRole.clauseObservation clause qualifiers objectQualifiers
    (some {governance with concreteParticipant := oid "other.board"})
  let wrongIssuer : FactKey Nat := {key with role := wrongRole}
  let wrongPerson ← (root.locatedConditionDemands (0 : Nat) (oid "other.applicant")).toOption
  let wrongEvent ← (root.locatedConditionDemands (1 : Nat) person).toOption
  guard (plan.evaluate .established [(key,.established)] == .established &&
    plan.evaluate .established [(key,.negated)] == .negated &&
    plan.evaluate .established [] == .undetermined &&
    plan.evaluate .established [(wrongIssuer,.established)] == .undetermined &&
    [wrongPerson,wrongEvent].all (fun wrong =>
      plan.evaluate .established (wrong.demands.map fun (_,fact) => (fact,.established)) == .undetermined))
  let changed ← selectedEdit s (fun i row => if i == board.id then
    {row with grammar.dependency := some .obj} else row)
  let bad ← (changed.atEdition provision .enactedinitial).toOption
  let node ← (query bad `authorization).toOption
  guard ((node.locatedConditionDemands (0 : Nat) person).toOption.isNone)
  let classified ← selectedEdit s (fun i row => if i == board.id then
    {row with value := row.value.map (fun bindings => bindings.map fun value =>
      {value with identity := none, referent := some (.category ⟨"fixture.actor.system"⟩ ⟨"fixture.board"⟩)})}
    else row)
  let bad ← (classified.atEdition provision .enactedinitial).toOption
  let node ← (query bad `authorization).toOption
  return (node.locatedConditionDemands (0 : Nat) person).toOption.isNone).getD false
#guard check
end ExplicitSubjectClauseCondition
