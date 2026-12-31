import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Enumeration
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Entity.Organization
import CnLaw.Kernel.Entity.RelationEvidence
import CnLaw.Kernel.Temporal.Query
import CnLaw.Kernel.Entity.ActorIdentityEvidence

/-! Executable example for the author guide. The rule and sources are synthetic. -/
namespace CnLaw.AuthorRelationExample

open CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Organization CnLaw.LegalModel CnLaw.Objects CnLaw.TemporalValidity

edition_family for registered "fixture-author-relation" titled "作者建模示例" where
  enacted ("2020-01-01", 20200101)

formalized_article exampleArticle retained_from .enacted2020 where
  | S acceptApplication source 1 "1"
    | S .adjunction .advcl .all as prerequisites
      | S condition ready
        | NOUN "凭证" .nsubj
        | ADJ "齐备" as ready
      | CCONJ "且"
      | ADP .adjunction .obl as valid condition valid
        | ADP "在"
        | NOUN .obl
          | NOUN "有效期"
          | PART "内" .case
    | PUNCT "，"
    | NOUN "机关" .nsubj =>
        model office : ObjectId := ⟨"example.office"⟩ =>
          { explanation := "", value := .term office }
    | VERB
      | VERB "受理" =>
          model process : ObjectId := ⟨"example.process"⟩ =>
            { explanation := "", value := .term process }
      | NOUN "申请" .obj =>
          model application : ObjectId := ⟨"example.application"⟩ =>
            { explanation := "", value := .term application }
    | PUNCT "。"

formalized_article numberedArticle retained_from .enacted2020 source 2 where
  | S numbered source "1"
    | VERB as entries
      | VERB source "1[1].1"
        | PUNCT "a)"
        | VERB "accept" =>
            model first : ObjectId := ⟨"example.accept"⟩ => { explanation := "Synthetic action." }
      | VERB source "1[1].2"
        | VERB "reject" =>
            model second : ObjectId := ⟨"example.reject"⟩ => { explanation := "Synthetic action." }

formalized_article heterogeneousNumberedArticle retained_from .enacted2020 source 3 where
  | S mixedNumbered source "1"
    | VERB as entries
      | VERB source "1[1].1"
        | VERB "act" =>
            model firstAct : ObjectId := ⟨"example.accept"⟩ => { explanation := "" }
        | NOUN "target" =>
            model targetRef : ObjectRef := (.category ⟨"example.classification"⟩ ⟨"example.category"⟩) => { explanation := "" }
      | NOUN source "1[1].2"
        | DET "other" =>
            model openness : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "" }
        | NOUN "items" =>
            model remaining : ObjectId := ⟨"example.remaining"⟩ => { explanation := "" }

formalized_article nativeAuthorityArticle retained_from .enacted2020 source 4 where
  | S nativeAuthority source "1"
    | PROPN "council" .nsubj =>
        model council : ObjectRef := (.object ⟨"example.council"⟩) => { explanation := "" }
    | VERB
      | VERB "exercise" =>
          model exercise : ObjectId := ⟨"example.exercise"⟩ => { explanation := "" }
      | NOUN "powers" => model modality : CnLaw.NKind := .power => { explanation := "" }
      | PUNCT ":"
      | VERB as items
        | VERB source "1[1].1"
          | PUNCT "a)"
          | VERB
            | VERB .contrast
              | VERB "perform" .compound
                , { explanation := "Grammatical support without an independent action." }
              | VERB
                | VERB "approve" export_term approvalTerm => model approveFirst : ObjectId := ⟨"example.approve"⟩ => { explanation := "" }
              | NOUN .obj
                | NOUN "first" => model targetFirst : ObjectId := ⟨"example.first"⟩ => { explanation := "" }
                | CCONJ "and"
                | NOUN "additional" .conj => model additionalTarget : ObjectId := ⟨"example.additional"⟩ => { explanation := "" }
            | PUNCT ","
            | CCONJ "but"
              , { explanation := "A contrasting independent restriction." }
            | VERB
              | AUX "must not" .aux => model restrictApproval : CnLaw.NKind := .prohibition => { explanation := "" }
              | VERB "violate" => model violate : ObjectId := ⟨"example.violate"⟩ => { explanation := "" }
              | NOUN "principle" .obj => model principle : ObjectId := ⟨"example.principle"⟩ => { explanation := "" }
          | CCONJ "and"
          | VERB .conj
            | NOUN "second" .obj => model targetSecond : ObjectId := ⟨"example.second"⟩ => { explanation := "" }
            | VERB "approve" => model approveSecond := nativeAuthority.approveFirst => { explanation := "" }
          | CCONJ "and"
          | VERB .conj
            | ADP .adjunction .obl
              | ADP "concerning" => model themeRole : ArgumentStructure.ThetaRole := .theme => { explanation := "" }
              | NOUN "law" .obl => model themeLaw : ObjectId := ⟨"example.law"⟩ => { explanation := "" }
            | VERB "amend" => model amendLaw : ObjectId := ⟨"example.amend"⟩ => { explanation := "" }
        | VERB source "1[1].2"
          | PUNCT "b)"
          | NOUN
            | DET "other" .det =>
                model enumeration : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "" }
            | NOUN "powers" => model remainder : ObjectId := ⟨"example.remainder"⟩ => { explanation := "" }

formalized_article anonymousAuthorityArticle retained_from .enacted2020 source 5 where
  | S anonymousAuthority source "1"
    | PROPN "council" .nsubj => model council : ObjectId := ⟨"example.council"⟩
    | VERB
      | VERB "exercise"
      | NOUN "powers" => model modality : NKind := .power
      | PUNCT ":"
      | VERB as items
        | VERB source "1[1].1"
          | PUNCT "a)"
          | VERB
            | VERB "approve" => use_term nativeAuthority.approvalTerm
            | NOUN "request" .obj => model request : ObjectId := ⟨"example.request"⟩

-- The same ordinary list geometry without any printed item numbers.
formalized_article unnumberedAuthorityArticle retained_from .enacted2020 source 6 where
  | S unnumberedAuthority source "1"
    | PROPN "council" .nsubj => model council : ObjectId := ⟨"example.council"⟩
    | VERB
      | VERB "exercise"
      | NOUN "powers" => model modality : NKind := .power
      | PUNCT ":"
      | VERB as items
        | VERB
          | VERB "approve" => model approve : ObjectId := ⟨"example.approve"⟩
          | NOUN "request" .obj => model request : ObjectId := ⟨"example.request"⟩
        | CCONJ "and"
        | VERB .conj
          | VERB "reject" => model reject : ObjectId := ⟨"example.reject"⟩
          | NOUN "appeal" .obj => model appeal : ObjectId := ⟨"example.appeal"⟩
        | CCONJ "and"
        | VERB .conj
          | NOUN
            | DET "other" .det =>
                model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive
            | NOUN "powers" => model remainder : ObjectId := ⟨"example.remainder"⟩

-- Identical unnumbered coordination, but an actual duty header: geometry
-- succeeds without establishing the authority application.
formalized_article unnumberedDutyArticle retained_from .enacted2020 source 7 where
  | S unnumberedDuty source "1"
    | PROPN "council" .nsubj => model council : ObjectId := ⟨"example.council"⟩
    | VERB
      | VERB "perform"
      | NOUN "duties" => model modality : NKind := .duty
      | PUNCT ":"
      | VERB as items
        | VERB
          | VERB "approve" => model approve : ObjectId := ⟨"example.approve"⟩
          | NOUN "request" .obj => model request : ObjectId := ⟨"example.request"⟩
        | CCONJ "and"
        | VERB .conj
          | VERB "reject" => model reject : ObjectId := ⟨"example.reject"⟩
          | NOUN "appeal" .obj => model appeal : ObjectId := ⟨"example.appeal"⟩

private def office : ObjectId := ⟨"example.office"⟩
private def process : ObjectId := ⟨"example.process"⟩
private def application : ObjectId := ⟨"example.application"⟩

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (number,text) ← if key == exampleArticle.key `acceptApplication then
      some (1,"凭证齐备且在有效期内，机关受理申请。")
    else if key == numberedArticle.key `numbered then some (2,"a)acceptreject")
    else if key == heterogeneousNumberedArticle.key `mixedNumbered then some (3,"acttargetotheritems")
    else if key == nativeAuthorityArticle.key `nativeAuthority then
      some (4,"councilexercisepowers:a)performapprovefirstandadditional,butmust notviolateprincipleandsecondapproveandconcerninglawamendb)otherpowers")
    else if key == anonymousAuthorityArticle.key `anonymousAuthority then
      some (5,"councilexercisepowers:a)approverequest")
    else if key == unnumberedAuthorityArticle.key `unnumberedAuthority then
      some (6,"councilexercisepowers:approverequestandrejectappealandotherpowers")
    else if key == unnumberedDutyArticle.key `unnumberedDuty then
      some (7,"councilperformduties:approverequestandrejectappeal")
    else none
  return ⟨key,⟨"fixture","author-relation-example",number,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref number "1" text⟩

private def database := (registry editionFamily.reference? (fun key ref => do
  let actual ← editionFamily.reference? .enacted2020
  guard (actual == ref)
  pin key .enacted2020) pin [exampleArticle,numberedArticle,heterogeneousNumberedArticle,nativeAuthorityArticle,anonymousAuthorityArticle,unnumberedAuthorityArticle,unnumberedDutyArticle]).toOption

private def selectedAcceptance (db : Registry Edition) (inside : Bool) :=
  select db (exampleArticle.key `acceptApplication)
    ((articlePreparedWindows.windowIndex articleOrdinals.editions).selectionAtLegalDay
      (if inside then 20200101 else 20191231))

private def field {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (name : Lean.Name) : Option (Cursor s) := (Static.query s name).toOption.map Hit.cursor

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (unnumberedAuthorityArticle.key `unnumberedAuthority) .enacted2020).toOption
  let list ← field s `unnumberedAuthority.items
  let group ← list.enumerationGroup.toOption
  let powers ← list.governedPowers.toOption
  let [first,second,remainder] := powers | none
  let .error .missingField := list.evaluateMembers (fun _ => .established) | none
  guard (group.members.map (·.id) == powers.map (·.item.id) && group.modifiers.isEmpty &&
    group.members.all (·.node.row.grammar.address.isNone) &&
    list.numberedMembers.toOption.isNone && list.numberedPowers.toOption.isNone &&
    (list.powerItem (.sentence "1" 1 [1])).toOption.isNone)
  let approve ← (first.action `unnumberedAuthority.approve).toOption
  let reject ← (second.action `unnumberedAuthority.reject).toOption
  guard ((first.action `unnumberedAuthority.reject).toOption.isNone &&
    (second.action `unnumberedAuthority.approve).toOption.isNone &&
    approve.action.identity == some ⟨"example.approve"⟩ &&
    reject.action.identity == some ⟨"example.reject"⟩ &&
    (approve.evaluate .established (fun _ => .established)).toOption == some .established &&
    (reject.evaluate .established (fun _ => .undetermined)).toOption == some .undetermined)
  let other ← (remainder.exercisesMatching (fun (id : ObjectId) => some id)).toOption
  let extent ← field s `unnumberedAuthority.extent
  let some (.enumerationExtent extentKind) := extent.binding.bind (·.meaning) | none
  guard (other.isEmpty && extentKind == .nonExhaustive &&
    (CnLaw.Interpretation.EnumerationExtent.disposition extentKind false).assess (fun _ => .undetermined) == .undetermined)
  let d ← (db.atEdition (unnumberedDutyArticle.key `unnumberedDuty) .enacted2020).toOption
  let dutyList ← field d `unnumberedDuty.items
  let dutyGroup ← dutyList.enumerationGroup.toOption
  return dutyGroup.members.length == 2 && dutyList.governedPowers.toOption.isNone).getD false

private def selectedQuotation : Option String := do
  let db ← database
  let s ← (selectedAcceptance db true).toOption
  return s.record.site.source.quotation

#guard selectedQuotation == some "凭证齐备且在有效期内，机关受理申请。"

private def conditions (ready valid : FactStatus) : Option FactStatus := do
  let db ← database
  let s ← (selectedAcceptance db true).toOption
  let root ← (Static.query s `acceptApplication.prerequisites).toOption
  let plan ← (interpretAssessment root).toOption
  guard (plan.inputs == [`acceptApplication.ready,`acceptApplication.valid])
  return (plan.evaluate (fun name => if name == `acceptApplication.ready then ready
    else if name == `acceptApplication.valid then valid else .undetermined)).status

#guard conditions .established .established == some .established
#guard conditions .negated .established == some .negated
#guard conditions .established .negated == some .negated
#guard conditions .established .undetermined == some .undetermined
#guard conditions .undetermined .established == some .undetermined

-- Actual selected law, not an invented occurrence. The independent caller
-- date chooses the recorded legal window before reading its relation.
private def query (who action what : ObjectId) (inside : Bool) : Option Bool := do
  let db ← database
  let s ← (selectedAcceptance db inside).toOption
  let verb ← field s `acceptApplication.process
  let p ← (verb.predicateContentFor none).toOption
  let actor ← p.subject
  let target ← p.object
  let a ← actor.nominalHead.toOption
  let t ← target.nominalHead.toOption
  guard (a.objectId.toOption == some who && verb.objectId.toOption == some action &&
    t.objectId.toOption == some what)
  return true

#guard query office process application true == some true
#guard query ⟨"other.office"⟩ process application true == none
#guard query office ⟨"other.action"⟩ application true == none
#guard query office process ⟨"other.object"⟩ true == none
#guard query office process application false == none

private def acceptance (who : ObjectId) (inside : Bool)
    (ready valid : FactStatus) : Option FactStatus := do
  guard ((query who process application inside) == some true)
  conditions ready valid

#guard acceptance ⟨"example.office"⟩ true .established .established == some .established
#guard acceptance ⟨"example.office"⟩ true .negated .established == some .negated
#guard acceptance ⟨"example.office"⟩ true .established .negated == some .negated
#guard acceptance ⟨"example.office"⟩ true .undetermined .established == some .undetermined
#guard acceptance ⟨"example.office"⟩ true .established .undetermined == some .undetermined
#guard acceptance ⟨"other.office"⟩ true .established .established == none
#guard acceptance ⟨"example.office"⟩ false .established .established == none

-- The raw payload inventory is inspected from actual selected row IDs,
-- never a second generated heterogeneous model or author instance.
private def actualPayloads {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (item : Cursor s) : Option (List SourcePayloadBinding) := do
  let mut result := []
  for id in [item.node.start:item.id+1] do
    let some node := Cursor.at? s id | none
    if node.node.row.value.isSome || node.node.row.grammar.references.any (fun link =>
        match link with | .alias .. => true | _ => false) then
      let values ← node.semanticPayloads.toOption
      let traces ← node.semanticPayloadsWithOrigin.toOption
      guard (traces.map (·.value) == values)
      for resolved in traces do
        unless resolved.value.declaration.all (node.node.row.names.contains ·) do
          -- An unchanged alias retains the canonical declaration. Check the
          -- local occurrence and its exact independently selected origin,
          -- rather than require the origin's declaration to be local here.
          let declared ← resolved.value.declaration
          let [(localName,target)] := node.node.row.grammar.references.filterMap (fun link =>
            match link with
            | .alias localName target .unchanged => some (localName,target)
            | _ => none) | none
          let localHit ← (Static.query s localName).toOption
          let originHit ← (Static.query s declared).toOption
          let [aliasStep,atom] := resolved.steps | none
          guard (node.node.row.names.contains localName && localHit.cursor.id == node.id &&
            originHit.cursor.id != node.id && target == declared &&
            aliasStep.owner == key && aliasStep.kind == .unchangedAlias &&
            aliasStep.target == some target && aliasStep.targetOwner == some key &&
            aliasStep.evidence.isNone && atom.owner == key && atom.kind == .atom &&
            atom.evidence == some (evidence originHit) &&
            (originHit.node.row.value.getD []).contains resolved.value)
      result := result ++ values
  return result

private def printedLabel {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (item : Cursor s) : Option String := do
  let first ← item.children.bind List.head?
  return if first.node.children.isEmpty && first.node.row.grammar.category == .lex .PUNCT
    then first.spelling else ""

private def itemRows {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (list : Cursor s) : Option (List (String × List SourcePayloadBinding)) := do
  let items ← list.children
  guard (items.length == 2)
  let prior ← [1,2].mapM fun n => do
    let item ← (list.numberedItem (.sentence "1" 1 [n])).toOption
    return (← printedLabel item,← actualPayloads item)
  let members ← list.numberedMembers.toOption
  guard (members.map Prod.fst == [.sentence "1" 1 [1], .sentence "1" 1 [2]])
  guard (members.map (fun (_, member) => member.id) == items.map (·.id))
  let common ← members.mapM fun (_, item) => do
    return (← printedLabel item,← actualPayloads item)
  guard (common == prior)
  return prior

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (numberedArticle.key `numbered) .enacted2020).toOption
  let list ← field s `numbered.entries
  let rows ← itemRows list
  return rows.map (fun (label,values) => (label,values.map (·.identity))) ==
    [("a)",[some ⟨"example.accept"⟩]),("",[some ⟨"example.reject"⟩])]).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (heterogeneousNumberedArticle.key `mixedNumbered) .enacted2020).toOption
  let list ← field s `mixedNumbered.entries
  let rows ← itemRows list
  return match rows with
  | [(_, [act,target]),(_, [extent,remainder])] =>
    act.identity == some ⟨"example.accept"⟩ &&
    target.referent == some (.category ⟨"example.classification"⟩ ⟨"example.category"⟩) &&
    extent.meaning == some (.enumerationExtent .nonExhaustive) &&
    remainder.identity == some ⟨"example.remaining"⟩
  | _ => false).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (heterogeneousNumberedArticle.key `mixedNumbered) .enacted2020).toOption
  let root ← field s `mixedNumbered
  let list ← field s `mixedNumbered.entries
  let [actual] ← root.children | none
  let rows ← itemRows list
  let raw ← actualPayloads actual
  return actual.id == list.id && list.node.start >= root.node.start &&
    rows.flatMap Prod.snd == raw && validate s s.record.site s.record.tree.rows).getD false

private def nativeTargets {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (exercise : Exercise s) : Option (List ObjectId) := do
  let [target] := exercise.arguments | none
  let body ← if target.node.row.grammar.dependency == some .obj then some target
    else if target.node.row.grammar.dependency == some .obl then do
      let (marker,actual) ← target.adposition .obl
      guard (marker.binding.any (·.meaning == some (.participantRole .theme)))
      pure actual
    else none
  let members ← body.nominalSelections.toOption
  members.mapM fun row => do
    guard (!row.collective)
    row.head.objectId.toOption

private def geometryOption {A : Type} (label : String) (result : Option A) : Except String A :=
  match result with
  | some value => .ok value
  | none => .error label

private def geometryGuard (label : String) (condition : Bool) : Except String Unit :=
  if condition then .ok () else .error label

private def geometryResult {A : Type} (label : String) (result : Except Failure A) : Except String A :=
  match result with
  | .ok value => .ok value
  | .error issue => .error (label ++ ": " ++ reprStr issue)

private def authorityGeometryChecked {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) : Except String Bool := do
  let list ← geometryOption "list" (field s `nativeAuthority.items)
  let numbered ← geometryResult "numbered" list.numberedMembers
  let [(firstAddress,firstMember),(secondAddress,secondMember)] := numbered | throw "pattern 3"
  geometryGuard "guard 4" (firstAddress == .sentence "1" 1 [1] && secondAddress == .sentence "1" 1 [2] &&
    firstMember.id != secondMember.id)
  let firstItem ← geometryResult "firstItem" (list.powerItem (.sentence "1" 1 [1]))
  let secondItem ← geometryResult "secondItem" (list.powerItem (.sentence "1" 1 [2]))
  geometryGuard "guard 8" (firstItem.item.id == firstMember.id && secondItem.item.id == secondMember.id)
  let powers ← geometryResult "numberedPowers" list.numberedPowers
  let [firstShared,secondShared] := powers | throw "numbered power count"
  geometryGuard "numbered common header" (firstShared.item.id == firstItem.item.id &&
    secondShared.item.id == secondItem.item.id &&
    firstShared.modality.id == firstItem.modality.id && secondShared.modality.id == secondItem.modality.id &&
    firstShared.subject.map (·.id) == firstItem.subject.map (·.id) &&
    secondShared.subject.map (·.id) == secondItem.subject.map (·.id))
  let first ← geometryResult "first" (firstItem.action `nativeAuthority.approveFirst)
  let second ← geometryResult "second" (firstItem.action `nativeAuthority.approveSecond)
  let third ← geometryResult "third" (firstItem.action `nativeAuthority.amendLaw)
  let approveOnly := fun (id : ObjectId) => if id == ⟨"example.approve"⟩ then some id else none
  let allApprovals ← geometryResult "allApprovals" (firstItem.exercisesMatching approveOnly)
  let [(firstId,firstExercise),(secondId,secondExercise)] := allApprovals |
    throw ("approval count=" ++ toString allApprovals.length)
  geometryGuard "guard 15" (firstId == secondId && firstExercise.action.id == first.action.id &&
    secondExercise.action.id == second.action.id &&
    firstExercise.arguments.map (·.id) == first.arguments.map (·.id) &&
    secondExercise.arguments.map (·.id) == second.arguments.map (·.id) &&
    firstExercise.prohibitions.map (·.id) == first.prohibitions.map (·.id) &&
    secondExercise.prohibitions.map (·.id) == second.prohibitions.map (·.id))
  let negative := fun (id : ObjectId) => if id == ⟨"example.violate"⟩ then some id else none
  let .error .wrongSource := firstItem.exercisesMatching negative | throw "pattern 22"
  let noneHere ← geometryResult "noneHere" (secondItem.exercisesMatching approveOnly)
  geometryGuard "guard 24" noneHere.isEmpty
  let firstTargets ← geometryOption "firstTargets" (nativeTargets first)
  let secondTargets ← geometryOption "secondTargets" (nativeTargets second)
  let thirdTargets ← geometryOption "thirdTargets" (nativeTargets third)
  let [restriction] := first.prohibitions | throw "pattern 28"
  let violate ← geometryOption "violate" (field s `nativeAuthority.violate)
  let ban ← geometryOption "ban" (field s `nativeAuthority.restrictApproval)
  let [restrictionModal] := (restriction.children.getD []).filter (·.modality == some .prohibition) | throw "pattern 31"
  let basis ← geometryOption "basis" (field s `nativeAuthority.remainder)
  let extent ← geometryOption "extent" (field s `nativeAuthority.enumeration)
  let window ← geometryOption "window" (articlePreparedWindows.windowForReference? s.ref)
  let actor ← geometryOption "actor" (firstItem.subject.bind fun node => node.objectId.toOption)
  let action ← geometryOption "action" (first.action.objectId.toOption)
  let target ← geometryOption "target" (firstTargets.head?)
  let reading : ConceptReading := {
    source := s.record.site.source
    methods := [.literal]
    conclusion := "Independent synthetic relation observation"
    scopeNote := "Not an inferred grant." }
  let clock : TemporalValidity.EditionClock Nat := { legalDay := id }
  let relation := TemporalRelation.during window clock reading actor action target
  let agrees := fun (r : ConceptReading) (_ : Nat) => r.source == s.record.site.source
  let ask := fun facts day => TemporalRelation.uniqueTruthAt facts agrees actor action target day
  let contrary := {relation with affirmed := false}
  geometryGuard "guard 48" (ask [relation] 20191231 == none && ask [relation] 20200101 == some true &&
    ask [] 20200101 == none && ask [contrary] 20200101 == some false &&
    ask [relation,contrary] 20200101 == none &&
    TemporalRelation.uniqueTruthAt [relation] (fun _ _ => false) actor action target 20200101 == none &&
    TemporalRelation.uniqueTruthAt [relation] agrees actor action ⟨"example.unlisted"⟩ 20200101 == none)
  for facts in [[relation],[contrary],[],[relation,contrary]] do
    let status := ((ask facts 20200101).map FactStatus.ofBool).getD .undetermined
    let observed := fun c : Cursor s => if c.id == restriction.id then .negated else .established
    geometryGuard "guard 56" ((first.evaluate status observed).toOption == some status)
  let some (.enumerationExtent extentKind) := extent.binding.bind (·.meaning) | throw "pattern 57"
  let unlisted := fun (id : ObjectId) =>
    if id == ⟨"example.unlisted"⟩ then some id else none
  let absentFirst ← geometryResult "absentFirst" (firstItem.exercisesMatching unlisted)
  let absentSecond ← geometryResult "absentSecond" (secondItem.exercisesMatching unlisted)
  let absent := CnLaw.Interpretation.EnumerationExtent.disposition extentKind
    (!(absentFirst ++ absentSecond).isEmpty)
  geometryGuard "guard 64" (absent == .observe &&
    absent.assess (fun _ => .undetermined) == .undetermined)
  let listedDisposition := CnLaw.Interpretation.EnumerationExtent.disposition extentKind (!allApprovals.isEmpty)
  let within := listedDisposition.assess (fun _ => .undetermined)
  geometryGuard "guard 68" (within == .established)
  for exception in [FactStatus.established,.negated,.undetermined] do
    let observed := fun c : Cursor s => if c.id == restriction.id then exception else .established
    geometryGuard "guard 71" ((first.evaluate within observed).toOption == some exception.not)
  let actualPayloads ← geometryOption "actualPayloads" (actualPayloads firstItem.item)
  let firstLabel ← geometryOption "firstLabel" (printedLabel firstItem.item)
  let secondLabel ← geometryOption "secondLabel" (printedLabel secondItem.item)
  geometryGuard "terminal 1" (firstLabel == "a)" && secondLabel == "b)")
  geometryGuard "terminal 2" (first.action.objectId.toOption == some ⟨"example.approve"⟩)
  geometryGuard "terminal 3" (second.action.objectId.toOption == first.action.objectId.toOption)
  geometryGuard "terminal 4" (first.action.id != second.action.id && third.action.objectId.toOption == some ⟨"example.amend"⟩)
  geometryGuard "terminal 5" (firstTargets == [⟨"example.first"⟩,⟨"example.additional"⟩])
  geometryGuard "terminal 6" (secondTargets == [⟨"example.second"⟩] && thirdTargets == [⟨"example.law"⟩])
  geometryGuard "terminal 7" (third.arguments.any (·.node.row.grammar.dependency == some .obl))
  geometryGuard "terminal 8" (second.prohibitions.isEmpty && third.prohibitions.isEmpty)
  geometryGuard "terminal 9" (restriction.node.start ≤ violate.id && violate.id ≤ restriction.id)
  geometryGuard "terminal 10" (violate.objectId.toOption == some ⟨"example.violate"⟩ && restrictionModal.id == ban.id)
  geometryGuard "terminal 11" (first.conditions.isEmpty)
  geometryGuard "terminal 12-13" (actualPayloads.any (fun b =>
    b.identity == some ⟨"example.additional"⟩ && b.declaration == some `nativeAuthority.additionalTarget))
  geometryGuard "terminal 14" (secondItem.item.node.start ≤ basis.id && basis.id ≤ secondItem.item.id)
  geometryGuard "terminal 15" (secondItem.item.node.start ≤ extent.id && extent.id ≤ secondItem.item.id)
  geometryGuard "terminal 16" (extent.node.row.grammar.dependency == some .det)
  geometryGuard "terminal 17" (extent.binding.any (·.meaning == some (.enumerationExtent .nonExhaustive)))
  geometryGuard "terminal 18" (basis.objectId.toOption == some ⟨"example.remainder"⟩)
  return true

private def authorityGeometry {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) : Option Bool := (authorityGeometryChecked s).toOption

#eval (show Except String Bool from do
  let db ← geometryOption "registry" database
  let s ← geometryResult "selected" (db.atEdition (nativeAuthorityArticle.key `nativeAuthority) .enacted2020)
  authorityGeometryChecked s)

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (nativeAuthorityArticle.key `nativeAuthority) .enacted2020).toOption
  return authorityGeometry s == some true).getD false

-- The selected whole quotation is unchanged when an independently stored
-- alias/citation resolver loses or duplicates the exact registered model.
private def referenceDiagnostics : Except String Bool := do
  let db ← geometryOption "reference registry" database
  let key := nativeAuthorityArticle.key `nativeAuthority
  let e := Edition.enacted2020
  let s ← geometryResult "reference selected" (db.atEdition key e)
  let second ← geometryOption "reference second" (field s `nativeAuthority.approveSecond)
  let [name] := second.node.row.grammar.references.filterMap (fun link =>
    match link with | .alias localKey .. => some localKey | _ => none) | throw "reference alias pattern"
  let project := fun (id : ObjectId) => if id == ⟨"example.approve"⟩ then some id else none
  for duplicate in [false,true] do
    let altered : Registry Edition := {db with model := fun k edition n => do
      if k == key && edition == e && n == name then
        if duplicate then
          let payload ← db.model k edition n
          return payload ++ payload
        else throw .missingEvidence
      else db.model k edition n}
    let selected ← geometryResult "altered alias selected" (altered.atEdition key e)
    let list ← geometryOption "altered alias list" (field selected `nativeAuthority.items)
    let item ← geometryResult "altered item" (list.powerItem (.sentence "1" 1 [1]))
    let result := item.exercisesMatching project
    let matchesExpected : Bool := match result with
      | .error .conflict => duplicate
      | .error .missingEvidence => !duplicate
      | _ => false
    geometryGuard ("negative result, duplicate=" ++ toString duplicate ++ ", result=" ++
      (match result with
        | .ok values => "ok " ++ toString values.length
        | .error issue => reprStr issue)) matchesExpected
  let anonymousKey := anonymousAuthorityArticle.key `anonymousAuthority
  let selected ← geometryResult "anonymous selected" (db.atEdition anonymousKey e)
  let list ← geometryOption "anonymous list" (field selected `anonymousAuthority.items)
  let item ← geometryResult "anonymous item" (list.powerItem (.sentence "1" 1 [1]))
  let [(_,exercise)] ← geometryResult "anonymous action" (item.exercisesMatching project) | throw "anonymous count"
  geometryGuard "anonymous spelling and names" (exercise.action.node.row.names.isEmpty && exercise.action.spelling == "approve")
  for duplicate in [false,true] do
    let changedTargets := fun (k : ProvisionId) (edition : Edition) (n : Lean.Name) =>
      let original := db.targets k edition n
      if k == anonymousKey && edition == e then
        if duplicate then (original ++ original) else []
      else original
    let altered : Registry Edition := { db with targets := changedTargets }
    let chosen ← geometryResult "altered anonymous selected" (altered.atEdition anonymousKey e)
    let list ← geometryOption "altered anonymous list" (field chosen `anonymousAuthority.items)
    let item ← geometryResult "altered item" (list.powerItem (.sentence "1" 1 [1]))
    let result := item.exercisesMatching project
    let matchesExpected : Bool := match result with
      | .error .conflict => duplicate
      | .error .missingEvidence => !duplicate
      | _ => false
    geometryGuard ("negative result, duplicate=" ++ toString duplicate ++ ", result=" ++
      (match result with
        | .ok values => "ok " ++ toString values.length
        | .error issue => reprStr issue)) matchesExpected
  return true

#eval referenceDiagnostics
#guard referenceDiagnostics.toOption == some true

private def alteredAuthority {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (rows : Program Label Bindings) : Option Bool := do
  guard (authorityGeometry s == some true)
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
  let replacement : CnLaw.Syntax.Static.Record Label Bindings := ⟨s.record.site,tree⟩
  let altered := {db with record := fun id e =>
    if id == key && e == s.edition then .ok replacement else db.record id e}
  let fresh ← (altered.atEdition key s.edition).toOption
  return authorityGeometry fresh != some true

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (nativeAuthorityArticle.key `nativeAuthority) .enacted2020).toOption
  let mutate := fun (field : Lean.Name) (role : UD.DepRel) => s.record.tree.rows.map fun row =>
    if row.names.contains field then {row with grammar := {row.grammar with dependency := some role}}
    else row
  return [(`nativeAuthority.targetSecond,UD.DepRel.obl),(`nativeAuthority.enumeration,.amod),
    (`nativeAuthority.themeLaw,.obj)].all (fun (name,role) =>
      alteredAuthority s (mutate name role) == some true)).getD false

-- A contrast is a real pair of distinct clause projections. In static
-- rows there is no independent generated endpoint tuple to forge: move
-- the marker to the prohibition's own (wrong) projection instead.
#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (nativeAuthorityArticle.key `nativeAuthority) .enacted2020).toOption
  let ban ← field s `nativeAuthority.restrictApproval
  let parent ← ban.parent?
  let noLink := s.record.tree.rows.map fun row =>
    if row.grammar.link == some .contrast then {row with grammar := {row.grammar with link := none}}
    else row
  let self := match noLink[parent.id]? with
    | some row => noLink.set parent.id {row with grammar := {row.grammar with link := some .contrast}}
    | none => noLink
  return alteredAuthority s noLink == some true && alteredAuthority s self == some true).getD false

-- A selected source payload cannot be replaced by a detached stale model.
-- In the new data-only architecture, the stale payload is an attempted
-- alteration of the exact certified row, and is rejected before reading.
#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (nativeAuthorityArticle.key `nativeAuthority) .enacted2020).toOption
  let remove := s.record.tree.rows.map fun row =>
    if row.names.contains `nativeAuthority.additionalTarget then {row with value := none} else row
  let rename := s.record.tree.rows.map fun row =>
    if row.names.contains `nativeAuthority.additionalTarget then
      {row with value := row.value.map (List.map fun v => {v with declaration := some `incorrectOccurrence})}
    else row
  return alteredAuthority s remove == some true && alteredAuthority s rename == some true).getD false

end CnLaw.AuthorRelationExample

namespace CnLaw.AuthorRelationExample.Lifecycle
open CnLaw.Objects CnLaw.Objects.RelationClaims CnLaw.LegalModel

private def legalSystem : ObjectId := ⟨"fixture.system.legal"⟩
private def registrySystem : ObjectId := ⟨"fixture.system.registry"⟩
private def subject : ObjectId := ⟨"fixture.object"⟩
private def corporation : ObjectId := ⟨"fixture.category.corporation"⟩
private def company : ObjectId := ⟨"fixture.category.company"⟩
private def organization : ObjectId := ⟨"fixture.category.organization"⟩

private def facts : List (DatedClaim Nat String) :=
  [existenceRecord ⟨"fixture.exists"⟩ subject ⟨fun t => 2 ≤ t && t < 5⟩
      (.recorded "synthetic constitutive act") true,
   existenceRecord ⟨"fixture.terminated"⟩ subject ⟨fun t => 5 ≤ t⟩
      (.recorded "synthetic terminating event") false,
   classificationRecord ⟨"fixture.classification"⟩ legalSystem subject corporation ⟨fun _ => true⟩
      (.recorded "synthetic classification evidence") true,
   subcategoryRecord ⟨"fixture.corporation-company"⟩ legalSystem corporation company ⟨fun _ => true⟩
      (.recorded "synthetic hierarchy source") true,
   subcategoryRecord ⟨"fixture.company-organization"⟩ legalSystem company organization ⟨fun t => t < 4⟩
      (.recorded "synthetic hierarchy source") true]

private def classify (category : ObjectId) (instant : Nat) :=
  classificationAt facts (fun _ _ => false) legalSystem subject category instant

#guard classify organization 1 == none
#guard classify organization 2 == some true
#guard classify company 4 == some true
#guard classify organization 4 == none
#guard classify company 5 == some false

-- An applicable hierarchy with no evidence of the object's life or its own
-- category cannot create those facts.
#guard (classificationAt (facts.drop 2) (fun _ _ => false) legalSystem subject organization 2) == none
#guard (classificationAt (facts.take 1 ++ facts.drop 3) (fun _ _ => false) legalSystem subject organization 2) == none

-- A positive inference and an explicit negative remain a conflict.
#guard (classificationAt
  (classificationRecord ⟨"fixture.denial"⟩ legalSystem subject organization ⟨fun _ => true⟩
    (.recorded "synthetic contrary evidence") false :: facts)
  (fun _ _ => false) legalSystem subject organization 2) == none

-- One object and identical category keys at the same instant. Registry
-- evidence neither negates a legal inference nor borrows its missing edge.
private def mixedFacts : List (DatedClaim Nat String) :=
  facts ++
    [classificationRecord ⟨"fixture.registry.company"⟩ registrySystem subject corporation
       ⟨fun _ => true⟩ (.recorded "synthetic registry classification") true,
     classificationRecord ⟨"fixture.registry.denial"⟩ registrySystem subject organization
       ⟨fun _ => true⟩ (.recorded "synthetic registry denial") false,
     subcategoryRecord ⟨"fixture.registry.edge"⟩ registrySystem company organization
       ⟨fun _ => true⟩ (.recorded "synthetic registry hierarchy") true]

#guard classificationAt mixedFacts (fun _ _ => false) legalSystem subject organization 2 == some true
#guard classificationAt mixedFacts (fun _ _ => false) registrySystem subject organization 2 == some false
#guard classificationAt mixedFacts (fun _ _ => false) registrySystem subject company 2 == none
#guard classificationAt mixedFacts (fun _ _ => false) legalSystem subject organization 4 == none

-- A distinct source can expressly make a legal category sufficient for a
-- registry category. Its scope and effective window apply to the derivation.
private def bridgeReading : CnLaw.Interpretation.Reading String :=
  { source := "synthetic cross-system rule"
    methods := [.literal]
    conclusion := "A legal company qualifies as a registry company."
    scopeNote := "Effective at instant 3 only." }

private def bridgePeriod : PropertyPeriod Nat := ⟨fun t => t == 3⟩

private def classifyWithBridge
    (rule : Option (CnLaw.Interpretation.Reading String))
    (records : List (DatedClaim Nat String)) (instant : Nat) : Option Bool :=
  let applies := fun (reading : CnLaw.Interpretation.Reading String) (t : Nat) =>
    reading.source == bridgeReading.source && bridgePeriod.contains t
  let derived := match rule with
    | some reading =>
      if applies reading instant &&
          classificationAt records applies legalSystem subject company instant == some true then
        classificationRecord ⟨"fixture.bridge"⟩ registrySystem subject company
          bridgePeriod (.interpreted reading) true :: records
      else records
    | none => records
  classificationAt derived applies registrySystem subject company instant

#guard classifyWithBridge none mixedFacts 3 == none
#guard classifyWithBridge (some bridgeReading) mixedFacts 3 == some true
#guard classifyWithBridge (some bridgeReading) mixedFacts 2 == none
#guard classifyWithBridge (some bridgeReading) mixedFacts 4 == none
#guard classifyWithBridge (some bridgeReading) (mixedFacts.take 1) 3 == none
#guard classifyWithBridge (some { bridgeReading with source := "wrong source" }) mixedFacts 3 == none

private def resolve (ref : ObjectRef) (instant : Nat) : Option Bool :=
  ref.matchesAt subject mixedFacts (fun _ _ => false) instant

#guard resolve (.object subject) 2 == some true
#guard resolve (.object subject) 1 == none
#guard resolve (.object subject) 5 == some false
#guard resolve (.object corporation) 2 == some false
#guard resolve (.category legalSystem organization) 2 == some true
#guard resolve (.category registrySystem organization) 2 == some false
#guard resolve (.category registrySystem company) 2 == none
#guard resolve (.category legalSystem organization) 4 == none
#guard resolve .unidentified 2 == none

end CnLaw.AuthorRelationExample.Lifecycle

-- Identity scopes are supplied by the caller. The entire typed category
-- group is validated before evidence may establish any disjunct.
namespace CnLaw.AuthorRelationExample.ActorCategories
open CnLaw.Organization CnLaw.Objects CnLaw.TemporalValidity CnLaw.LegalModel
open CnLaw.Semantics.Shared.LegalIdentityRelations

private def actor : ObjectId := ⟨"fixture.actor"⟩
private def system := RelationClaims.identitySystem
private def organization := RelationClaims.Category.organization
private def window : ProvisionWindow := ⟨.corpus "fixture-identity", 20200101, none⟩
private def observations : DatedActorObservation Bool Nat Nat :=
  let basis := PropertyBasis.recorded 1
  let period : PropertyPeriod Bool := ⟨id⟩
  ⟨actor, 7, true, { legalDay := fun _ => 20200101 },
    ⟨[], [], [
      RelationClaims.existenceRecord ⟨"fixture.life"⟩ actor period basis true,
      RelationClaims.classificationRecord ⟨"fixture.class"⟩ system actor organization period basis true]⟩,
    fun _ _ => true⟩

#guard DatedActorObservation.queryCategories window 7 [.category system organization]
    (fun _ => {}) observations == some .established
#guard DatedActorObservation.queryCategories window 7 [.category system organization]
    (fun _ => { registrationIn := some ⟨"fixture.area"⟩ }) observations == some .undetermined
#guard (DatedActorObservation.queryCategories window 7
    [.category system organization, .category ⟨"fixture.other-system"⟩ organization]
    (fun _ => {}) observations).isNone
#guard (DatedActorObservation.queryCategories window 7
    [.category system organization, .object actor] (fun _ => {}) observations).isNone
#guard (DatedActorObservation.queryCategories window 7 [] (fun _ => {}) observations).isNone
#guard (DatedActorObservation.queryCategories window 8 [.category system organization]
    (fun _ => {}) observations).isNone

end CnLaw.AuthorRelationExample.ActorCategories

-- The query uses the category reference's own system and distinguishes false
-- from unknown. These are synthetic observations, not statutory definitions.
namespace CnLaw.AuthorRelationExample.TypedClassification
open CnLaw.Objects CnLaw.TemporalValidity CnLaw.LegalModel CnLaw.Syntax.Static

#guard (show Option Bool from do
  let db ← database
  let selected ← (selectedAcceptance db true).toOption
  let actual ← field selected `acceptApplication.office
  let subject ← actual.objectId.toOption
  let reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
    {source := selected.record.site.source,methods := [.literal],
      conclusion := "Synthetic acceptance.",scopeNote := "Selected source."}
  let basis := PropertyBasis.recorded reading.source
  let key := RelationClaims.classificationKey
  let system : ObjectId := ⟨"fixture.classification.primary"⟩
  let other : ObjectId := ⟨"fixture.classification.secondary"⟩
  let category : ObjectId := ⟨"fixture.category"⟩
  let life := RelationClaims.existenceRecord ⟨"fixture.existence"⟩ subject ⟨id⟩ basis true
  let positive := RelationClaims.classificationRecord ⟨"fixture.positive"⟩ system subject category ⟨id⟩ basis true
  let negative := RelationClaims.classificationRecord ⟨"fixture.negative"⟩ other subject category ⟨id⟩ basis false
  let evidence : CnLaw.Syntax.RelationClaims.EvidenceAt Bool :=
    ⟨true, [⟨key, [reading], []⟩], [life, positive, negative], fun _ _ => true⟩
  return evidence.classificationAt subject (.category system category) == some true &&
    evidence.classificationAt subject (.category other category) == some false &&
    evidence.classificationAt subject (.category ⟨"fixture.unknown-system"⟩ category) == none &&
    evidence.classificationAt subject (.object subject) == none &&
    evidence.classificationAt subject .unidentified == none &&
    ({ evidence with instant := false }).classificationAt subject (.category system category) == none &&
    ({ evidence with definitions := [⟨key, [reading, reading], []⟩] }).classificationAt subject (.category system category) == none).getD false

end CnLaw.AuthorRelationExample.TypedClassification
