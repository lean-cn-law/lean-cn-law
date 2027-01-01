import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Predication.ProofAssembly
import CnLaw.Kernel.Syntax.Tree.Comparison
import CnLaw.Kernel.Syntax.Artifact.Codec

/-! Synthetic source-pinned linguistic viewpoint, not real legal facts. -/
namespace NativePredicateViewpoint
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects

edition_family for registered "native-predicate-viewpoint" titled "Fixture" where
  enacted ("2020-01-01", 20200101)

formalized_article fixture retained_from .enacted2020 where
  | S first source 1 "1"
    | NOUN "A" .nsubj
    | VERB
      | VERB "does" => model act : ObjectId := ⟨"act"⟩
      | PART "done" .aux => model marker : Aspect.ViewpointType := .perfective
      | NOUN "B" .obj
  | S second source 1 "2"
    | NOUN "A" .nsubj
    | VERB
      | AUX "will" .aux => model marker : Aspect.ViewpointType := .prospective
      | VERB "does" => model act : ObjectId := ⟨"act"⟩
      | NOUN "B" .obj
  | S third source 1 "3"
    | NOUN "A" .nsubj
    | VERB
      | AUX "ongoing" .aux => model marker : Aspect.ViewpointType := .imperfective
      | AUX "must" .aux => model required : NKind := .duty
      | VERB "does" => model act : ObjectId := ⟨"act"⟩
      | NOUN "B" .obj
  | S fourth source 1 "4"
    | NOUN "A" .nsubj
    | VERB
      | ADV "prior" .advmod => model marker : Aspect.ViewpointType := .perfect
      | ADV "gradual" .advmod => model description : LexicalPredicateModifier := .gradualChange
      | VERB "does" => model act : ObjectId := ⟨"act"⟩
      | NOUN "B" .obj
  | S absent source 1 "5"
    | NOUN "A" .nsubj
    | VERB
      | VERB "does" => model act : ObjectId := ⟨"act"⟩
      | NOUN "B" .obj
  | S competing source 1 "6"
    | NOUN "A" .nsubj
    | VERB
      | AUX "prior" .aux => model marker : Aspect.ViewpointType := .perfect
      | AUX "will" .aux => model alternate : Aspect.ViewpointType := .prospective
      | VERB "does" => model act : ObjectId := ⟨"act"⟩
      | NOUN "B" .obj

  | S coordinated source 1 "7"
    | NOUN "A" .nsubj
    | VERB
      | VERB
        | VERB "first" => model left : ObjectId := ⟨"first"⟩
        | PART "done" .aux => model leftView : Aspect.ViewpointType := .perfective
        | ADV "persistent" .advmod => model progression : LexicalPredicateModifier := .persistentProgression
        | NOUN "B" .obj
      | CCONJ "and"
      | VERB .conj
        | AUX "will" .aux => model rightView : Aspect.ViewpointType := .prospective
        | VERB "second" => model right : ObjectId := ⟨"second"⟩
        | NOUN "C" .obj

  | S shared source 1 "8"
    | NOUN "A" .nsubj
    | VERB
      | AUX "will" .aux => model future : Aspect.ViewpointType := .prospective
      | ADV "continue" .advmod => model phase : Aspect.Phasal := .continuation
      | ADV "staged" .advmod => model progression : LexicalPredicateModifier := .stagedChange
      | VERB
        | VERB "first" => model left : ObjectId := ⟨"first"⟩
        | NOUN "B" .obj
      | CCONJ "and"
      | VERB .conj
        | VERB "second" => model right : ObjectId := ⟨"second"⟩
        | NOUN "C" .obj

  | S wrongShared source 1 "9"
    | AUX "will" .aux => model future : Aspect.ViewpointType := .prospective
    | VERB
      | VERB "first" => model left : ObjectId := ⟨"first"⟩
      | NOUN "B" .obj
    | VERB
      | VERB "second" => model right : ObjectId := ⟨"second"⟩
      | NOUN "C" .obj

  | S time10 source 1 "10"
    | NOUN "A" .nsubj
    | VERB
      | NOUN .obl
        | NOUN "reference"
        | ADP "before" .case => model time : Tense.Connective.Relation := .before
      | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S time11 source 1 "11"
    | NOUN "A" .nsubj
    | VERB
      | NOUN .obl
        | NOUN "reference"
        | ADP "after" .case => model time : Tense.Connective.Relation := .after
      | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S time12 source 1 "12"
    | NOUN "A" .nsubj
    | VERB
      | NOUN .obl
        | NOUN "reference"
        | ADP "asSoonAs" .case => model time : Tense.Connective.Relation := .asSoonAs
      | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S time13 source 1 "13"
    | NOUN "A" .nsubj
    | VERB
      | NOUN .obl
        | NOUN "reference"
        | ADP "when_" .case => model time : Tense.Connective.Relation := .when_
      | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S time14 source 1 "14"
    | NOUN "A" .nsubj
    | VERB
      | NOUN .obl
        | NOUN "reference"
        | ADP "whenever" .case => model time : Tense.Connective.Relation := .whenever
      | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S time15 source 1 "15"
    | NOUN "A" .nsubj
    | VERB
      | NOUN .obl
        | NOUN "reference"
        | ADP "while_" .case => model time : Tense.Connective.Relation := .while_
      | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S time16 source 1 "16"
    | NOUN "A" .nsubj
    | VERB
      | NOUN .obl
        | NOUN "reference"
        | ADP "asLongAs" .case => model time : Tense.Connective.Relation := .asLongAs
      | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S time17 source 1 "17"
    | NOUN "A" .nsubj
    | VERB
      | NOUN .obl
        | NOUN "reference"
        | ADP "until_" .case => model time : Tense.Connective.Relation := .until_
      | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S time18 source 1 "18"
    | NOUN "A" .nsubj
    | VERB
      | NOUN .obl
        | NOUN "reference"
        | ADP "since" .case => model time : Tense.Connective.Relation := .since
      | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S clausalTime source 1 "19"
    | S .adjunction .advcl
      | NOUN "B" .nsubj
      | VERB "happens"
      | SCONJ "after" .mark => model relative : Tense.Connective.Relation := .after
    | NOUN "A" .nsubj
    | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S ambiguousTime source 1 "20"
    | NOUN "A" .nsubj
    | VERB
      | NOUN .obl
        | NOUN "reference"
        | ADP "before" .case => model one : Tense.Connective.Relation := .before
        | ADP "after" .case => model two : Tense.Connective.Relation := .after
      | VERB "does" => model act : ObjectId := ⟨"act"⟩

  | S linkResult source 1 "21"
    | NOUN "A" .nsubj
    | VERB "acts" => model act : ObjectId := ⟨"act"⟩
    | CCONJ "therefore" => model marker : Clause.Linking := .result
    | VERB "results" => model outcome : ObjectId := ⟨"outcome"⟩

  | S linkWrong source 1 "22"
    | NOUN "A" .nsubj
    | NOUN "therefore" .obj => model marker : Clause.Linking := .result
    | VERB "results" => model outcome : ObjectId := ⟨"outcome"⟩

  | S linkMissing source 1 "23"
    | CCONJ "therefore" => model marker : Clause.Linking := .result
    | VERB "results" => model outcome : ObjectId := ⟨"outcome"⟩

  | S linkCompeting source 1 "24"
    | VERB "acts" => model act : ObjectId := ⟨"act"⟩
    | CCONJ "therefore" => model marker : Clause.Linking := .result
    | VERB "leads" => model intermediate : ObjectId := ⟨"intermediate"⟩
    | CCONJ "but" => model other : Clause.Linking := .contrast
    | VERB "results" => model outcome : ObjectId := ⟨"outcome"⟩

  | S nominalFocus source 1 "25"
    | NOUN "A" .nsubj
    | ADV "mainly" .advmod => model focus : LexicalPredicateModifier := .principalFocus
    | AUX "is" .cop
    | NOUN "B"

  | S nominalQuality source 1 "26"
    | NOUN .nsubj as subject
      | ADJ "broad" .amod => model quality : LexicalModifier := .broadScope
      | NOUN "group" => model group : ObjectId := ⟨"group"⟩
    | VERB
      | VERB "does" => model act : ObjectId := ⟨"act"⟩
      | NOUN "B" .obj => model target : ObjectId := ⟨"target"⟩

  | S propositionScope source 1 "27"
    | NOUN "A" .nsubj
    | VERB
      | VERB
        | ADV "still" .advmod => model scope : LexicalModifier := .continuingRelevance
        | ADV "not" .advmod => model negate : SourceOperation := .negation
        | VERB "completed" => model first : ObjectId := ⟨"first"⟩
      | CCONJ "and"
      | VERB .conj
        | ADV "also" .advmod => model addition : LexicalModifier := .additiveFocus
        | VERB "expects" => model second : ObjectId := ⟨"second"⟩

  | S degreeWrongHost source 1 "28"
    | NOUN "A" .nsubj
    | VERB
      | ADJ "highest" .amod => model degree : SourceOperation := .upperExtremum
      | VERB "acts" => model act : ObjectId := ⟨"act"⟩
      | NOUN "B" .obj

  | S degreeCompeting source 1 "29"
    | NOUN "A" .nsubj
    | VERB
      | VERB "acts" => model act : ObjectId := ⟨"act"⟩
      | NOUN .obj
        | ADJ "highest" .amod => model topDegree : SourceOperation := .upperExtremum
        | ADJ "lowest" .amod => model lowDegree : SourceOperation := .lowerExtremum
        | NOUN "B"

  | S portionWrongHost source 1 "30"
    | NOUN "A" .nsubj
    | VERB
      | DET "one" .det => model part : SourceOperation := .partitivePortion
      | VERB "acts" => model act : ObjectId := ⟨"act"⟩
      | NOUN "B" .obj

  | S descriptiveExistence source 1 "31"
    | VERB
      | VERB "exists" => model existsClaim : CnLaw.LegalModel.ScopeQuantifier := .existential
      | S .ccomp
        | NOUN "B" .nsubj => model participant : ObjectId := ⟨"B"⟩
        | VERB "acts" => model act : ObjectId := ⟨"act"⟩

  | S requiredExistence source 1 "32"
    | VERB
      | AUX "must" .aux => model force : NKind := .duty
      | VERB "exists" => model existsClaim : CnLaw.LegalModel.ScopeQuantifier := .existential
      | S .ccomp
        | NOUN "B" .nsubj => model participant : ObjectId := ⟨"B"⟩
        | VERB "acts" => model act : ObjectId := ⟨"act"⟩

  | S wrongUniversal source 1 "33"
    | VERB
      | VERB "every" => model existsClaim : CnLaw.LegalModel.ScopeQuantifier := .universal
      | S .ccomp
        | NOUN "B" .nsubj
        | VERB "acts"

  | S wrongExistentialSubject source 1 "34"
    | VERB
      | VERB "exists" => model existsClaim : CnLaw.LegalModel.ScopeQuantifier := .existential
      | S .ccomp
        | VERB "acts"

  | S wrongExistentialObject source 1 "35"
    | VERB
      | VERB "exists" => model existsClaim : CnLaw.LegalModel.ScopeQuantifier := .existential
      | NOUN "B" .obj
      | S .ccomp
        | NOUN "C" .nsubj
        | VERB "acts"

  | S linguisticModal source 1 "36"
    | NOUN "A" .nsubj
    | VERB
      | VERB
        | AUX "can" .aux => model force : ModalForce := .possibility =>
            model flavor : ModalFlavor := .circumstantial
        | VERB "act" => model first : ObjectId := ⟨"first"⟩
      | CCONJ "and"
      | VERB .conj
        | AUX "may" .aux => model legal : NKind := .permission
        | VERB "other" => model second : ObjectId := ⟨"second"⟩

  | S nominalCharacter source 1 "40"
    | NOUN .nsubj as subject
      | NOUN "grassroots" .nmod => model level : LexicalModifier := .grassrootsCharacter
      | ADJ "mass" .amod => model mass : LexicalModifier := .massCharacter
      | NOUN
        | NOUN "self-governance" .nmod => model selfGovernance : LexicalModifier := .selfGovernanceCharacter
        | NOUN "group" => model group : ObjectId := ⟨"group"⟩
    | VERB
      | VERB "supports" => model act : ObjectId := ⟨"supports"⟩
      | NOUN .obj as target
        | ADJ "local" .amod => model locality : LexicalModifier := .localCharacter
        | NOUN "work" => model work : ObjectId := ⟨"work"⟩

private def checks : Option Bool := do
  let printed := [(fixture.key `first,"1","AdoesdoneB"),(fixture.key `second,"2","AwilldoesB"),
    (fixture.key `third,"3","AongoingmustdoesB"),(fixture.key `fourth,"4","ApriorgradualdoesB"),
    (fixture.key `absent,"5","AdoesB"),(fixture.key `competing,"6","ApriorwilldoesB"),(fixture.key `coordinated,"7","AfirstdonepersistentBandwillsecondC"),
    (fixture.key `shared,"8","AwillcontinuestagedfirstBandsecondC"),
    (fixture.key `wrongShared,"9","willfirstBsecondC"),
    (fixture.key `time10,"10","Areferencebeforedoes"),
    (fixture.key `time11,"11","Areferenceafterdoes"),
    (fixture.key `time12,"12","AreferenceasSoonAsdoes"),
    (fixture.key `time13,"13","Areferencewhen_does"),
    (fixture.key `time14,"14","Areferencewheneverdoes"),
    (fixture.key `time15,"15","Areferencewhile_does"),
    (fixture.key `time16,"16","AreferenceasLongAsdoes"),
    (fixture.key `time17,"17","Areferenceuntil_does"),
    (fixture.key `time18,"18","Areferencesincedoes"),
    (fixture.key `clausalTime,"19","BhappensafterAdoes"),
    (fixture.key `ambiguousTime,"20","Areferencebeforeafterdoes"),
    (fixture.key `linkResult,"21","Aactsthereforeresults"),
    (fixture.key `linkWrong,"22","Athereforeresults"),
    (fixture.key `linkMissing,"23","thereforeresults"),
    (fixture.key `linkCompeting,"24","actsthereforeleadsbutresults"),
    (fixture.key `nominalFocus,"25","AmainlyisB"),
    (fixture.key `nominalQuality,"26","broadgroupdoesB"),
    (fixture.key `propositionScope,"27","Astillnotcompletedandalsoexpects"),
    (fixture.key `degreeWrongHost,"28","AhighestactsB"),
    (fixture.key `degreeCompeting,"29","AactshighestlowestB"),
    (fixture.key `portionWrongHost,"30","AoneactsB"),
    (fixture.key `descriptiveExistence,"31","existsBacts"),
    (fixture.key `requiredExistence,"32","mustexistsBacts"),
    (fixture.key `wrongUniversal,"33","everyBacts"),
    (fixture.key `wrongExistentialSubject,"34","existsacts"),
    (fixture.key `wrongExistentialObject,"35","existsBCacts"),
    (fixture.key `linguisticModal,"36","Acanactandmayother"),
    (fixture.key `nominalCharacter,"40","grassrootsmassself-governancegroupsupportslocalwork")]
  let pin := fun key e => do
    let (_,paragraph,text) ← printed.find? fun row => row.1 == key
    let stamp ← editionFamily.reference? e
    return (⟨key,⟨"fixture","fixture-digest",.ordinary 1,[← paragraph.toNat?]⟩,
      .paragraph paragraph,LawSource.SourceText.inEdition stamp (.ordinary 1) paragraph text⟩ : Site)
  let db ← (registry editionFamily.reference? (fun key stamp => do
    guard (editionFamily.reference? .enacted2020 == some stamp)
    pin key .enacted2020) pin [fixture]).toOption
  for (name,kind,modal) in [(`first,.perfective,none),(`second,.prospective,none),
      (`third,.imperfective,some NKind.duty),(`fourth,.perfect,none)] do
    let s ← (db.atEdition (fixture.key name) .enacted2020).toOption
    let act ← (query s (name ++ `act)).toOption
    let expected ← (query s (name ++ `marker)).toOption
    let frame ← (act.cursor.predicateContentFor none).toOption
    let some (actual,value) ← frame.viewpoint.toOption | none
    guard (actual.id == expected.id && value == kind && frame.modal.bind Cursor.modality == modal &&
      actual.modality.isNone && [some UD.DepRel.aux,some .advmod].contains actual.node.row.grammar.dependency)
  let fourth ← (db.atEdition (fixture.key `fourth) .enacted2020).toOption
  let act ← (query fourth `fourth.act).toOption
  let expected ← (query fourth `fourth.description).toOption
  let frame ← (act.cursor.predicateContentFor none).toOption
  let [marker] ← frame.lexicalModifiers.toOption | none
  let host ← expected.cursor.parent?
  guard (marker.marker.id == expected.id && marker.host.id == host.id &&
    marker.meaning == .lexicalModifier .gradualChange && frame.modal.isNone)
  let absent ← (db.atEdition (fixture.key `absent) .enacted2020).toOption
  let act ← (query absent `absent.act).toOption
  let frame ← (act.cursor.predicateContentFor none).toOption
  let result ← frame.viewpoint.toOption
  guard result.isNone
  guard (frame.lexicalModifiers.toOption.any List.isEmpty)
  let competing ← (db.atEdition (fixture.key `competing) .enacted2020).toOption
  let act ← (query competing `competing.act).toOption
  let frame ← (act.cursor.predicateContentFor none).toOption
  guard frame.viewpoint.toOption.isNone
  let together ← (db.atEdition (fixture.key `coordinated) .enacted2020).toOption
  let left ← (query together `coordinated.left).toOption
  let right ← (query together `coordinated.right).toOption
  let l ← (query together `coordinated.leftView).toOption
  let r ← (query together `coordinated.rightView).toOption
  let first ← (left.cursor.predicateContentFor none).toOption
  let second ← (right.cursor.predicateContentFor none).toOption
  let some (actualL,lv) ← first.viewpoint.toOption | none
  let some (actualR,rv) ← second.viewpoint.toOption | none
  guard (actualL.id == l.id && actualR.id == r.id && l.id != r.id &&
    lv == .perfective && rv == .prospective)
  let expected ← (query together `coordinated.progression).toOption
  let [localMarker] ← first.lexicalModifiers.toOption | none
  let localHost ← expected.cursor.parent?
  guard (localMarker.marker.id == expected.id && localMarker.host.id == localHost.id &&
    localMarker.meaning == .lexicalModifier .persistentProgression &&
    second.lexicalModifiers.toOption.any List.isEmpty)
  let shared ← (db.atEdition (fixture.key `shared) .enacted2020).toOption
  let left ← (query shared `shared.left).toOption
  let right ← (query shared `shared.right).toOption
  let future ← (query shared `shared.future).toOption
  let phase ← (query shared `shared.phase).toOption
  let expectedHost ← future.cursor.parent?
  let sharedMarker ← (query shared `shared.progression).toOption
  for act in [left.cursor,right.cursor] do
    let frame ← (act.predicateContentFor none).toOption
    let values ← frame.aspects.toOption
    guard (values.length == 2 && values.all (fun item => item.host.id == expectedHost.id) &&
      values.any (fun item => item.marker.id == future.id && item.meaning == .viewpoint .prospective) &&
      values.any (fun item => item.marker.id == phase.id && item.meaning == .phase .continuation) &&
      frame.modal.isNone)
    let [modifier] ← frame.lexicalModifiers.toOption | none
    guard (modifier.marker.id == sharedMarker.id && modifier.host.id == expectedHost.id &&
      modifier.meaning == .lexicalModifier .stagedChange)
  let wrong ← (db.atEdition (fixture.key `wrongShared) .enacted2020).toOption
  let left ← (query wrong `wrongShared.left).toOption
  guard (left.cursor.predicateContentFor none).toOption.isNone
  for (name,expected) in [(`time10,.before), (`time11,.after), (`time12,.asSoonAs), (`time13,.when_), (`time14,.whenever), (`time15,.while_), (`time16,.asLongAs), (`time17,.until_), (`time18,.since)] do
    let selected ← (db.atEdition (fixture.key name) .enacted2020).toOption
    let act ← (query selected (name ++ `act)).toOption
    let expectedMarker ← (query selected (name ++ `time)).toOption
    let frame ← (act.cursor.predicateContentFor none).toOption
    let [value] ← frame.relativeEventTimes.toOption | none
    guard (value.relation == expected && value.marker.id == expectedMarker.id &&
      value.referencePredicates.isEmpty && frame.modal.isNone)
  let selected ← (db.atEdition (fixture.key `clausalTime) .enacted2020).toOption
  let act ← (query selected `clausalTime.act).toOption
  let frame ← (act.cursor.predicateContentFor none).toOption
  let [value] ← frame.relativeEventTimes.toOption | none
  let [prior] := value.referencePredicates | none
  guard (value.relation == .after && prior.predicate.spelling == "happens" &&
    prior.subject.any (fun c => c.spelling == "B") && frame.subject.any (fun c => c.spelling == "A"))
  let selected ← (db.atEdition (fixture.key `ambiguousTime) .enacted2020).toOption
  let act ← (query selected `ambiguousTime.act).toOption
  let frame ← (act.cursor.predicateContentFor none).toOption
  guard frame.relativeEventTimes.toOption.isNone
  let linked ← (db.atEdition (fixture.key `linkResult) .enacted2020).toOption
  let marker ← (query linked `linkResult.marker).toOption
  let act ← (query linked `linkResult.act).toOption
  let outcome ← (query linked `linkResult.outcome).toOption
  let link ← marker.cursor.clauseLinkSource.toOption
  guard (link.linking == .result && link.marker.id == marker.id &&
    link.left.getLast?.map Cursor.id == some act.id && link.right.map Cursor.id == [outcome.id] &&
    marker.cursor.modality.isNone)
  for name in [`linkWrong,`linkMissing,`linkCompeting] do
    let selected ← (db.atEdition (fixture.key name) .enacted2020).toOption
    let marker ← (query selected (name ++ `marker)).toOption
    guard marker.cursor.clauseLinkSource.toOption.isNone
  let nominal ← (db.atEdition (fixture.key `nominalFocus) .enacted2020).toOption
  let focus ← (query nominal `nominalFocus.focus).toOption
  let root ← (query nominal `nominalFocus).toOption
  let [content] ← root.cursor.copularContents.toOption | none
  let [marker] ← content.lexicalModifiers.toOption | none
  guard (marker.marker.id == focus.id && marker.host.id == root.id &&
    marker.meaning == .lexicalModifier .principalFocus &&
    content.predicateContent.toOption.isNone && content.layout.complement.spelling == "B")
  let selected ← (db.atEdition (fixture.key `nominalQuality) .enacted2020).toOption
  let subj ← (query selected `nominalQuality.subject).toOption
  let quality ← (query selected `nominalQuality.quality).toOption
  let target ← (query selected `nominalQuality.target).toOption
  let head ← (query selected `nominalQuality.group).toOption
  let act ← (query selected `nominalQuality.act).toOption
  let [member] ← subj.cursor.nominalSelections.toOption | none
  let [actual] ← member.lexicalModifiers.toOption | none
  let [other] ← target.cursor.nominalSelections.toOption | none
  let frame ← (act.cursor.predicateContentFor none).toOption
  guard (member.head.id == head.id && actual.marker.id == quality.id &&
    actual.host.id == subj.id && actual.meaning == .lexicalModifier .broadScope &&
    other.lexicalModifiers.toOption.any List.isEmpty && frame.lexicalModifiers.toOption.any List.isEmpty &&
    quality.cursor.objectReference.toOption.isNone && quality.cursor.modality.isNone)
  let selected ← (db.atEdition (fixture.key `propositionScope) .enacted2020).toOption
  let first ← (query selected `propositionScope.first).toOption
  let second ← (query selected `propositionScope.second).toOption
  let expected ← (query selected `propositionScope.scope).toOption
  let expectedNegation ← (query selected `propositionScope.negate).toOption
  let addition ← (query selected `propositionScope.addition).toOption
  let f ← (first.cursor.predicateContentFor none).toOption
  let g ← (second.cursor.predicateContentFor none).toOption
  let [one] ← f.lexicalModifiers.toOption | none
  let [two] ← g.lexicalModifiers.toOption | none
  let [(negation,_)] ← (f.roleMeanings .advmod (· == .operation .negation)).toOption | none
  guard (one.marker.id == expected.id && two.marker.id == addition.id &&
    one.host.id != two.host.id && negation.id == expectedNegation.id &&
    one.meaning == .lexicalModifier .continuingRelevance &&
    two.meaning == .lexicalModifier .additiveFocus &&
    (g.roleMeanings .advmod (· == .operation .negation)).toOption.any List.isEmpty &&
    f.aspects.toOption.any List.isEmpty && g.aspects.toOption.any List.isEmpty &&
    f.modal.isNone && g.modal.isNone)
  for (owner,field) in [(`degreeWrongHost,`degree),(`degreeCompeting,`topDegree),
      (`degreeCompeting,`lowDegree)] do
    let selected ← (db.atEdition (fixture.key owner) .enacted2020).toOption
    let marker ← (query selected (owner ++ field)).toOption
    guard marker.cursor.extremalSource.toOption.isNone
  let selected ← (db.atEdition (fixture.key `portionWrongHost) .enacted2020).toOption
  let marker ← (query selected `portionWrongHost.part).toOption
  guard marker.cursor.partitiveSource.toOption.isNone
  for (owner,kind) in [(`descriptiveExistence,none),(`requiredExistence,some NKind.duty)] do
    let selected ← (db.atEdition (fixture.key owner) .enacted2020).toOption
    let marker ← (query selected (owner ++ `existsClaim)).toOption
    let participant ← (query selected (owner ++ `participant)).toOption
    let act ← (query selected (owner ++ `act)).toOption
    let actual ← marker.cursor.existentialComplement.toOption
    let [content] := actual.content | none
    guard (actual.marker.id == marker.id && content.predicate.id == act.id &&
      content.subject.map Cursor.id == some participant.id &&
      actual.modality.bind Cursor.modality == kind && marker.cursor.modality.isNone &&
      act.cursor.existentialComplement.toOption.isNone)
  let nominal ← (db.atEdition (fixture.key `nominalCharacter) .enacted2020).toOption
  let subject ← (query nominal `nominalCharacter.subject).toOption
  let target ← (query nominal `nominalCharacter.target).toOption
  let level ← (query nominal `nominalCharacter.level).toOption
  let mass ← (query nominal `nominalCharacter.mass).toOption
  let selfGovernance ← (query nominal `nominalCharacter.selfGovernance).toOption
  let locality ← (query nominal `nominalCharacter.locality).toOption
  let [left] ← subject.cursor.nominalSelections.toOption | none
  let [right] ← target.cursor.nominalSelections.toOption | none
  let [l,m,g] ← left.lexicalModifiers.toOption | none
  let [t] ← right.lexicalModifiers.toOption | none
  guard (l.marker.id == level.id && m.marker.id == mass.id && g.marker.id == selfGovernance.id &&
    t.marker.id == locality.id && l.host.id == subject.id && m.host.id == subject.id &&
    g.host.id != subject.id && t.host.id == target.id &&
    [l,m,g,t].all (fun row => row.marker.objectReference.toOption.isNone))
  for owner in [`wrongUniversal,`wrongExistentialSubject,`wrongExistentialObject] do
    let selected ← (db.atEdition (fixture.key owner) .enacted2020).toOption
    let marker ← (query selected (owner ++ `existsClaim)).toOption
    guard marker.cursor.existentialComplement.toOption.isNone
  let selected ← (db.atEdition (fixture.key `linguisticModal) .enacted2020).toOption
  let force ← (query selected `linguisticModal.force).toOption
  let flavor ← (query selected `linguisticModal.flavor).toOption
  let first ← (query selected `linguisticModal.first).toOption
  let second ← (query selected `linguisticModal.second).toOption
  let actual ← (first.cursor.predicateContentFor none).toOption
  let other ← (second.cursor.predicateContentFor none).toOption
  let [marker] ← actual.linguisticModals.toOption | none
  guard (marker.marker.id == force.id && force.id == flavor.id &&
    marker.force == .possibility && marker.flavor == .circumstantial &&
    actual.modal.isNone && other.linguisticModals.toOption.any List.isEmpty &&
    other.modal.bind Cursor.modality == some .permission)
  return true
#guard checks == some true

/-- invalid aspect marker role -/
#guard_msgs (error, substring := true) in
formalized_article wrongRole retained_from .enacted2020 where
  | S passage source 1 "1"
    | PART "done" .obj => model marker : Aspect.ViewpointType := .perfective

/-- invalid lexical modifier role -/
#guard_msgs (error, substring := true) in
formalized_article wrongModifierRole retained_from .enacted2020 where
  | S passage source 1 "1"
    | ADV "gradual" .obj => model marker : LexicalPredicateModifier := .gradualChange

/-- invalid lexical modifier role -/
#guard_msgs (error, substring := true) in
formalized_article wrongModifierCategory retained_from .enacted2020 where
  | S passage source 1 "1"
    | ADJ "staged" .advmod => model marker : LexicalPredicateModifier := .stagedChange

/-- invalid lexical modifier role -/
#guard_msgs (error, substring := true) in
formalized_article wrongNominalQualityRole retained_from .enacted2020 where
  | S passage source 1 "1"
    | ADV "broad" .advmod => model marker : LexicalModifier := .broadScope

/-- invalid lexical modifier role -/
#guard_msgs (error, substring := true) in
formalized_article wrongPredicateAsQuality retained_from .enacted2020 where
  | S passage source 1 "1"
    | NOUN .nsubj
      | ADJ "gradual" .amod => model marker : LexicalModifier := .gradualChange
      | NOUN "group"

/-- invalid degree source role -/
#guard_msgs (error, substring := true) in
formalized_article wrongExtremumRole retained_from .enacted2020 where
  | S passage source 1 "1"
    | NOUN "highest" .obj => model marker : SourceOperation := .upperExtremum

/-- invalid degree source role -/
#guard_msgs (error, substring := true) in
formalized_article wrongPartitiveRole retained_from .enacted2020 where
  | S passage source 1 "1"
    | ADV "one of" .advmod => model marker : SourceOperation := .cohortMember

/-- invalid linguistic modality source -/
#guard_msgs (error, substring := true) in
formalized_article wrongLinguisticModalRole retained_from .enacted2020 where
  | S passage source 1 "1"
    | ADV "can" .advmod => model force : ModalForce := .possibility =>
        model flavor : ModalFlavor := .circumstantial

/-- invalid linguistic modality source -/
#guard_msgs (error, substring := true) in
formalized_article incompleteLinguisticModal retained_from .enacted2020 where
  | S passage source 1 "1"
    | AUX "can" .aux => model force : ModalForce := .possibility

/-- invalid relative event time marker role -/
#guard_msgs (error, substring := true) in
formalized_article wrongTimeRole retained_from .enacted2020 where
  | S passage source 1 "1"
    | ADP "after" .obj => model marker : Tense.Connective.Relation := .after

/-- invalid lexical modifier role -/
#guard_msgs (error, substring := true) in
formalized_article wrongNounQuality retained_from .enacted2020 where
  | S passage source 1 "1"
    | NOUN .nsubj
      | NOUN "broad" .nmod => model marker : LexicalModifier := .broadScope
      | NOUN "group"

/-- invalid lexical modifier role -/
#guard_msgs (error, substring := true) in
formalized_article wrongCharacterRole retained_from .enacted2020 where
  | S passage source 1 "1"
    | NOUN .nsubj
      | NOUN "grassroots" .obj => model marker : LexicalModifier := .grassrootsCharacter
      | NOUN "group"

/-- invalid lexical modifier role -/
#guard_msgs (error, substring := true) in
formalized_article wrongCharacterPredicate retained_from .enacted2020 where
  | S passage source 1 "1"
    | ADV "self-governed" .advmod => model marker : LexicalModifier := .selfGovernanceCharacter

-- The same typed data survives the canonical artifact; no special wire model.
private def codecChecks : Bool := (show Option Bool from do
  let packet ← (Artifact.Packet.fromArticles fixture.instrument fixture.domain
    editionFamily.reference? [fixture]).toOption
  let wire := Artifact.encode packet
  let .ok decoded := Artifact.decode (wire.toUTF8.size + 1) wire | none
  guard (decide (decoded = packet))
  let bad := wire.replace "prospective" "invalid-viewpoint"
  guard (bad != wire && (Artifact.decode (bad.toUTF8.size + 1) bad).toOption.isNone)
  let badPhase := wire.replace "continuation" "invalid-phase"
  guard (badPhase != wire && (Artifact.decode (badPhase.toUTF8.size + 1) badPhase).toOption.isNone)
  let badLexical := wire.replace "stagedChange" "invalid-lexical-modifier"
  guard (badLexical != wire && (Artifact.decode (badLexical.toUTF8.size + 1) badLexical).toOption.isNone)
  let badTime := wire.replace "asLongAs" "invalid-relative-time"
  guard (badTime != wire && (Artifact.decode (badTime.toUTF8.size + 1) badTime).toOption.isNone)
  let badForce := wire.replace "possibility" "invalid-modal-force"
  guard (badForce != wire && (Artifact.decode (badForce.toUTF8.size + 1) badForce).toOption.isNone)
  let badFlavor := wire.replace "circumstantial" "invalid-modal-flavor"
  guard (badFlavor != wire && (Artifact.decode (badFlavor.toUTF8.size + 1) badFlavor).toOption.isNone)
  return true).getD false
#guard codecChecks


-- Mechanical assembly accepts only a connected original step sequence.
-- Arbitrary cursors, not a particular law or a fixed source ID.
private def unrelatedStep (n : Nat) : Except Nat (Sum Nat Nat) := .ok (.inr n)

-- Synthetic trace hints are checked against arbitrary real source cursors
-- whose coordinate equality is an explicit proof premise.
private def discoveredTrace : Option (List (Nat × Nat × List Nat × Bool)) :=
  some [(10,11,[12,10,13],false),(11,14,[11,15],true)]
private def discoveredWrongShape : Option (List (Nat × Nat × List Nat × Bool)) :=
  some [(10,11,[13,10,12],false),(11,14,[11,15],true)]

example {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}
    (verb other parent marker target root punctuation : Cursor s)
    (verbCategory : verb.node.row.grammar.category = .lex .VERB)
    (verbDependency : verb.node.row.grammar.dependency = none)
    (verbAdjunction : verb.node.row.grammar.adjunction = false)
    (noController : verb.node.row.grammar.details.controlledSubjectFrom = none)
    (noModal : verb.annotatedModal = false)
    (parentFound : verb.parent? = some parent)
    (parentCategory : parent.node.row.grammar.category = .lex .VERB)
    (children : parent.children = some [marker,verb,target])
    (markerCategory : marker.node.row.grammar.category = .lex .ADV)
    (markerDependency : marker.node.row.grammar.dependency = some .advmod)
    (markerAdjunction : marker.node.row.grammar.adjunction = false)
    (targetCategory : target.node.row.grammar.category = .lex .NOUN)
    (targetDependency : target.node.row.grammar.dependency = some .obj)
    (targetAdjunction : target.node.row.grammar.adjunction = false)
    (roleRead : Cursor.roleMeaningsIn [marker] .advmod
      (fun meaning => meaning.isPredicateMarker || meaning.isLinguisticModal) = .ok [])
    (parentDependency : parent.node.row.grammar.dependency = none)
    (parentAdjunction : parent.node.row.grammar.adjunction = false)
    (parentController : parent.node.row.grammar.details.controlledSubjectFrom = none)
    (parentModal : parent.annotatedModal = false)
    (rootFound : parent.parent? = some root)
    (rootCategory : root.node.row.grammar.category = .S)
    (rootDependency : root.node.row.grammar.dependency = none)
    (rootModal : root.annotatedModal = false)
    (rootParentAbsent : root.parent? = none)
    (rootChildren : root.children = some [parent,punctuation])
    (punctCategory : punctuation.node.row.grammar.category = .lex .PUNCT)
    (punctDependency : punctuation.node.row.grammar.dependency = none)
    (punctAdjunction : punctuation.node.row.grammar.adjunction = false) : True := by
  have next := predicateWalkStep_initialObjectAndAdverb verb parent marker target verbCategory
    verbDependency verbAdjunction noController noModal parentFound parentCategory children
    markerCategory markerDependency markerAdjunction targetCategory targetDependency
    targetAdjunction [] roleRead
  have terminal := fun (v : Cursor s) (obj : Option (Cursor s)) =>
    predicateWalkStep_subjectlessSentence v parent root punctuation none obj none [] [] [marker]
      parentCategory parentDependency parentAdjunction parentController parentModal rootFound
      rootCategory rootDependency rootModal rootChildren punctCategory punctDependency punctAdjunction
      (root.inheritedDistributiveClauseScopes_noParent v none rootParentAbsent)
  have noInherited := root.inheritedDistributiveClauseScopes_noParent verb none rootParentAbsent
  have done := terminal verb (some target)
  have differentVerb := terminal other (some target)
  have differentObject := terminal verb none
  have valid := assemble_predicate_walk 0, [next,done]
  have notStep : (1 : Nat) = 1 := rfl
  have wrongReader : unrelatedStep 1 = .ok (.inr 1) := rfl
  fail_if_success have bad := assemble_predicate_walk 0, []
  fail_if_success have bad := assemble_predicate_walk 0, [notStep]
  fail_if_success have bad := assemble_predicate_walk 0, [wrongReader]
  fail_if_success have bad := assemble_predicate_walk 0, [next,wrongReader]
  fail_if_success have bad := assemble_predicate_walk 0, [next]
  fail_if_success have bad := assemble_predicate_walk 0, [done,next]
  fail_if_success have bad := assemble_predicate_walk 0, [done,done]
  fail_if_success have bad := assemble_predicate_walk 0, [next,differentVerb]
  fail_if_success have bad := assemble_predicate_walk 0, [next,differentObject]
  have generatedControls (coordinates :
      ([verb,parent,marker,target,root,punctuation] : List (Cursor s)).map (·.id) =
        [10,11,12,13,14,15]) : True := by
    let sameParent := parent
    have mappedChildren : sameParent.children =
        some ([marker,verb,target].map (fun c : Cursor s => c)) := by
      simpa only [sameParent,List.map_cons,List.map_nil] using children
    have generated := assemble_discovered_walk discoveredTrace, 0, verb, [10,11,12,13,14,15],
      [verb,parent,marker,target,root,punctuation], coordinates,
      [verbCategory,verbDependency,verbAdjunction,noController,noModal,parentFound,parentCategory,mappedChildren,
       markerCategory,markerDependency,markerAdjunction,targetCategory,targetDependency,targetAdjunction,
       roleRead,parentDependency,parentAdjunction,parentController,parentModal,rootFound,rootCategory,
       rootDependency,rootModal,rootChildren,punctCategory,punctDependency,punctAdjunction,noInherited]
    have sameReceipt : generated = valid := rfl
    fail_if_success
      have invalid := assemble_discovered_walk (discoveredTrace.map List.reverse), 0, verb,
        [10,11,12,13,14,15], [verb,parent,marker,target,root,punctuation], coordinates,
        [verbCategory,verbDependency,verbAdjunction,noController,noModal,parentFound,parentCategory,children,
         markerCategory,markerDependency,markerAdjunction,targetCategory,targetDependency,targetAdjunction,
         roleRead,parentDependency,parentAdjunction,parentController,parentModal,rootFound,rootCategory,
         rootDependency,rootModal,rootChildren,punctCategory,punctDependency,punctAdjunction,noInherited]
    fail_if_success
      have invalid := assemble_discovered_walk discoveredWrongShape, 0, verb, [10,11,12,13,14,15],
        [verb,parent,marker,target,root,punctuation], coordinates,
        [verbCategory,verbDependency,verbAdjunction,noController,noModal,parentFound,parentCategory,children,
         markerCategory,markerDependency,markerAdjunction,targetCategory,targetDependency,targetAdjunction,
         roleRead,parentDependency,parentAdjunction,parentController,parentModal,rootFound,rootCategory,
         rootDependency,rootModal,rootChildren,punctCategory,punctDependency,punctAdjunction,noInherited]
    fail_if_success
      have invalid := assemble_discovered_walk discoveredTrace, 0, verb, [10,11,12,13,14,15],
        [other,parent,marker,target,root,punctuation], coordinates,
        [verbCategory,verbDependency,verbAdjunction,noController,noModal,parentFound,parentCategory,children,
         markerCategory,markerDependency,markerAdjunction,targetCategory,targetDependency,targetAdjunction,
         roleRead,parentDependency,parentAdjunction,parentController,parentModal,rootFound,rootCategory,
         rootDependency,rootModal,rootChildren,punctCategory,punctDependency,punctAdjunction,noInherited]
    fail_if_success
      have invalid := assemble_discovered_walk discoveredTrace, 0, verb, [10,11,12,13,14,15],
        [verb,parent,marker,target,root,punctuation], coordinates,
        [verbCategory,verbDependency,verbAdjunction,noController,noModal,parentFound,parentCategory,children,
         markerCategory,markerDependency,markerAdjunction,targetCategory,targetDependency,targetAdjunction,
         parentDependency,parentAdjunction,parentController,parentModal,rootFound,rootCategory,
         rootDependency,rootModal,rootChildren,punctCategory,punctDependency,punctAdjunction,noInherited]
    fail_if_success
      have invalid := assemble_discovered_walk discoveredTrace, 0, verb, [10,11,12,13,14,15],
        [verb,parent,marker,target,root,punctuation], coordinates,
        [verbCategory,verbDependency,verbAdjunction,noController,noModal,parentFound,parentCategory,children,
         markerCategory,markerDependency,markerAdjunction,targetCategory,targetDependency,targetAdjunction,
         roleRead,parentDependency,parentAdjunction,parentController,parentModal,rootFound,rootCategory,
         rootDependency,rootModal,rootChildren,punctCategory,punctDependency,punctAdjunction]
    fail_if_success
      have invalid := assemble_discovered_walk discoveredWrongShape, 0, verb, [10,11,12,13,14,15],
        [verb,parent,marker,target,root,punctuation], coordinates,
        [verbCategory,verbDependency,verbAdjunction,noController,noModal,parentFound,parentCategory,mappedChildren,
         markerCategory,markerDependency,markerAdjunction,targetCategory,targetDependency,targetAdjunction,
         roleRead,parentDependency,parentAdjunction,parentController,parentModal,rootFound,rootCategory,
         rootDependency,rootModal,rootChildren,punctCategory,punctDependency,punctAdjunction,noInherited]
    trivial
  trivial

end NativePredicateViewpoint
