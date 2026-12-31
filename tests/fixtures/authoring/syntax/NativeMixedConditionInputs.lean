import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Facts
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
      | NOUN .any as holders condition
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

private def mixedRegistry := selectedRegistry fixture fun n =>
  if n == `prohibition then some (1,"1","Rules or orders must not conflict with law.")
  else if n == `multiple then some (1,"2","A or Buses A or C in D or E.") else none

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
