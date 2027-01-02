import CnLaw.Kernel.Syntax.Article
import CnLawNormVerify.ReviewSyntaxFacts
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Source.EditionRegistry

open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel CnLaw.Objects

edition_family for registered "fixture.alias-availability" titled "Alias availability" where
  enacted ("initial", 20000101)
  amended ("middle", 20010101)
  amended ("current", 20020101)

formalized_article exampleLaw retained_from .enactedinitial where
  | S later source 7 "1" retained_from .amendedmiddle
    | NOUN "later" export_term sharedTerm => model termValue : ObjectId := ⟨"shared"⟩ =>
      { explanation := "A later term.", value := .term termValue }
    | PUNCT "."
  | S earlier source 7 "2"
    | NOUN "earlier" => use_term later.sharedTerm => model aliasValue := later.termValue =>
      { explanation := "Original wording remains in force.", value := .term aliasValue }
    | PUNCT "."

-- Hierarchical source identities must remain kernel-computable, not only
-- runtime-evaluable. Preserve the original printed key and distinguish an
-- escaped single component from two plain components with the same text.
example : (exampleLaw.key `paragraph5.sentence1).key =
    "26:fixture.alias-availability10:exampleLawparagraph5.sentence1" := by decide +kernel
#guard (exampleLaw.key (Lean.Name.str .anonymous "paragraph5.sentence1")).key ==
    "26:fixture.alias-availability10:exampleLaw«paragraph5.sentence1»"
#guard exampleLaw.key (Lean.Name.str .anonymous "paragraph5.sentence1") !=
    exampleLaw.key `paragraph5.sentence1

-- A separate explicitly synthetic legal identity is retired before the
-- last edition. Its shared model definition remains available, but the
-- retired printed source is not recast as a current legal citation.
formalized_article retiredFixture retained_from .enactedinitial where
  | S old source 8 "1" retained_from .enactedinitial through .amendedmiddle
    | NOUN "office" => model former : ObjectId := ⟨"fixture.retired.office"⟩
    | PUNCT "."
  | S useOld source 8 "2"
    | NOUN "office" => model sharedOffice := old.former
    | PUNCT "."

-- A category declaration binds its stable key in the referenced system.
-- Neither a particular object's existence nor membership is given by this.
formalized_article categoryFixture retained_from .enactedinitial where
  | S systems source 9 "1"
    | NOUN "system" => model primary : ObjectId := ⟨"fixture.system.primary"⟩
    | NOUN "other" => model alternate : ObjectId := ⟨"fixture.system.other"⟩
    | PUNCT "."
  | S declaration source 9 "2" retained_from .enactedinitial through .amendedmiddle
    | NOUN "type" export_term categoryTerm =>
        model kind : ObjectRef := (.category systems.primary ⟨"fixture.category.type"⟩)
    | PUNCT "."
  | S useCategory source 9 "3"
    | NOUN "type" => model sharedKind := declaration.kind
    | NOUN "type" => model selector : ObjectRef := (.category systems.primary declaration.kind)
    | NOUN "type" => model wrongSystem : ObjectRef := (.category systems.alternate declaration.kind)
    | NOUN "type" => model wrongSpecific : ObjectRef := (.object declaration.kind)
    | NOUN "type" => model neutral : ObjectId := declaration.kind
    | PUNCT "."

-- A re-exporting named citation is an actual intervening source. Both
-- trace steps must remain, and a withdrawn origin cannot be replaced by
-- a same-spelling node or a cycle.
formalized_article chainFixture retained_from .enactedinitial where
  | S seed source 10 "1" retained_from .enactedinitial through .amendedmiddle
    | NOUN "term" export_term seedTerm => model seedValue : ObjectId := ⟨"fixture.chain"⟩
    | PUNCT "."
  | S relay source 10 "2"
    | NOUN "term" export_term relayTerm => use_term seed.seedTerm as relayValue
    | PUNCT "."
  | S consumer source 10 "3"
    | NOUN "term" => use_term relay.relayTerm as consumerValue
    | PUNCT "."
  | S cycleA source 10 "4"
    | NOUN "term" export_term cycleATerm => use_term cycleB.cycleBTerm as cycleAValue
    | PUNCT "."
  | S cycleB source 10 "5"
    | NOUN "term" export_term cycleBTerm => use_term cycleA.cycleATerm as cycleBValue
    | PUNCT "."
  | S unrelated source 10 "6"
    | NOUN "term" => model unrelatedValue : ObjectId := ⟨"fixture.unrelated"⟩
    | PUNCT "."

formalized_article roleOrigin retained_from .enactedinitial where
  | S roleDefinition source 11 "1" retained_from .enactedinitial through .amendedmiddle
    | ADV "mutual" .advmod => model direction : CnLaw.Syntax.RelationClaims.Direction := .mutual
    | VERB "acts"

formalized_article roleUsers retained_from .enactedinitial where
  | S roleUnique source 12 "1"
    | ADV "mutual" .advmod => model sharedMarker := roleDefinition.direction
    | ADV "plain" .advmod
    | ADV "wrong" .obj => model wrong : CnLaw.Syntax.RelationClaims.Direction := .mutual
    | VERB "acts"
  | S roleDuplicate source 12 "2"
    | ADV "mutual" .advmod => model sharedMarker := roleDefinition.direction
    | ADV "mutual" .advmod => model direct : CnLaw.Syntax.RelationClaims.Direction := .mutual
    | VERB "acts"
  | S roleAbsent source 12 "3"
    | ADV "wrong" .obj => model wrong : CnLaw.Syntax.RelationClaims.Direction := .mutual
    | ADV "plain" .advmod
    | VERB "acts"

private def editions := [Edition.enactedinitial,.amendedmiddle,.amendedcurrent]
private def shared : ObjectId := ⟨"shared"⟩

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let located : Option (ArticleId × String × Nat × String) :=
    if key == exampleLaw.key `earlier then some (7,"2",2,"earlier.")
    else if key == exampleLaw.key `later && e != .enactedinitial then some (7,"1",1,"later.")
    else if key == retiredFixture.key `old && e != .amendedcurrent then some (8,"1",1,"office.")
    else if key == retiredFixture.key `useOld then some (8,"2",2,"office.")
    else if key == categoryFixture.key `systems then some (9,"1",1,"systemother.")
    else if key == categoryFixture.key `declaration && e != .amendedcurrent then some (9,"2",2,"type.")
    else if key == categoryFixture.key `useCategory then some (9,"3",3,"typetypetypetypetype.")
    else if key == chainFixture.key `seed && e != .amendedcurrent then some (10,"1",1,"term.")
    else if key == chainFixture.key `relay then some (10,"2",2,"term.")
    else if key == chainFixture.key `consumer then some (10,"3",3,"term.")
    else if key == chainFixture.key `cycleA then some (10,"4",4,"term.")
    else if key == chainFixture.key `cycleB then some (10,"5",5,"term.")
    else if key == chainFixture.key `unrelated then some (10,"6",6,"term.")
    else if key == roleOrigin.key `roleDefinition && e != .amendedcurrent then some (11,"1",1,"mutualacts")
    else if key == roleUsers.key `roleUnique then some (12,"1",1,"mutualplainwrongacts")
    else if key == roleUsers.key `roleDuplicate then some (12,"2",2,"mutualmutualacts")
    else if key == roleUsers.key `roleAbsent then some (12,"3",3,"wrongplainacts")
    else none
  let (article,p,n,text) ← located
  return ⟨key,⟨"fixture","alias-availability-digest",article,[n]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref article p text⟩

private def database := (registry editionFamily.reference? (fun key ref => do
  let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
  pin key e) pin [exampleLaw,retiredFixture,categoryFixture,chainFixture]).toOption

private def roleDatabase (complete : Bool) := (registry editionFamily.reference? (fun key ref => do
  let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
  pin key e) pin (if complete then [roleOrigin,roleUsers] else [roleUsers])).toOption

private def directionMeaning : SourceAtomicMeaning → Bool
  | .relationDirection _ => true
  | _ => false

#guard editions.all fun e => (show Option Bool from do
  let db ← roleDatabase true
  let selected ← (db.atEdition (roleUsers.key `roleUnique) e).toOption
  let subject ← (query selected `roleUnique).toOption
  let aliased ← (query selected `roleUnique.sharedMarker).toOption
  let nodes ← subject.cursor.children
  let some (marker,value) ← (Cursor.uniqueRoleMeaningIn nodes .advmod directionMeaning).toOption | none
  guard (marker.id == aliased.id && value.meaning == some (.relationDirection .mutual) &&
    marker.node.row.grammar.dependency == some .advmod)
  let [trace] ← marker.semanticPayloadsWithOrigin.toOption | none
  let some origin := trace.steps.getLast? | none
  guard (trace.value == value && origin.owner == roleOrigin.key `roleDefinition)
  if e == .amendedcurrent then guard origin.evidence.isNone
  else
    let source ← (db.atEdition (roleOrigin.key `roleDefinition) e).toOption
    let declaration ← (query source `roleDefinition.direction).toOption
    guard (origin.evidence == some (evidence declaration))
  let duplicate ← (db.atEdition (roleUsers.key `roleDuplicate) e).toOption
  let root ← (query duplicate `roleDuplicate).toOption
  let parts ← root.cursor.children
  let [(first,_),(second,_)] ← (Cursor.roleMeaningsIn parts .advmod directionMeaning).toOption | none
  guard (first.id != second.id)
  let .error .conflict := Cursor.uniqueRoleMeaningIn parts .advmod directionMeaning | none
  let absent ← (db.atEdition (roleUsers.key `roleAbsent) e).toOption
  let root ← (query absent `roleAbsent).toOption
  let parts ← root.cursor.children
  guard ((Cursor.uniqueRoleMeaningIn parts .advmod directionMeaning).toOption.any Option.isNone)
  let missing ← roleDatabase false
  let broken ← (missing.atEdition (roleUsers.key `roleDuplicate) e).toOption
  let root ← (query broken `roleDuplicate).toOption
  let parts ← root.cursor.children
  guard ((Cursor.uniqueRoleMeaningIn parts .advmod directionMeaning).toOption.isNone)
  return true).getD false

-- A shared static model definition is not a source citation. The earlier
-- local alias remains typed even when its later printed origin is absent.
#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (exampleLaw.key `earlier) .enactedinitial).toOption
  let hit ← (query s `earlier.aliasValue).toOption
  let value ← hit.cursor.bound.toOption
  return value.identity == some shared && s.record.site.source.quotation == "earlier." &&
    (hit.cursor.resolve `later.sharedTerm).toOption.isNone).getD false

#guard database.any fun db =>
  (db.atEdition (exampleLaw.key `later) .enactedinitial).toOption.isNone

-- In both subsequent editions the citation identifies the genuine selected
-- origin, independently of the fact that its model identity is shared.
#guard [Edition.amendedmiddle,.amendedcurrent].all fun e => (show Option Bool from do
  let db ← database
  let earlier ← (db.atEdition (exampleLaw.key `earlier) e).toOption
  let later ← (db.atEdition (exampleLaw.key `later) e).toOption
  let hit ← (query earlier `earlier.aliasValue).toOption
  let target ← (query later `later.termValue).toOption
  let origin ← (hit.cursor.resolve `later.sharedTerm).toOption
  return earlier.record.site.source.quotation == "earlier." &&
    origin.targetKey == exampleLaw.key `later &&
    origin.target.record.site == later.record.site &&
    origin.origin.id == target.id &&
    (← hit.cursor.bound.toOption).identity == some shared &&
    (← origin.origin.bound.toOption).identity == (← target.cursor.bound.toOption).identity &&
    (← target.cursor.bound.toOption).identity == some shared).getD false

-- Future/retired source declarations and same-spelling citing nodes are
-- distinct from active citation evidence. Ordinary model values are equal
-- with and without the optional provenance on every selected edition.
#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (retiredFixture.key `useOld) e).toOption
  let hit ← (query s `useOld.sharedOffice).toOption
  let [withOrigin] ← hit.cursor.semanticPayloadsWithOrigin.toOption | none
  let [ordinary] ← hit.cursor.semanticPayloads.toOption | none
  guard (withOrigin.value == ordinary && ordinary.identity == some ⟨"fixture.retired.office"⟩)
  let [aliasStep,atom] := withOrigin.steps | none
  guard (aliasStep.owner == retiredFixture.key `useOld && aliasStep.kind == .unchangedAlias &&
    aliasStep.targetOwner == some (retiredFixture.key `old) && atom.owner == retiredFixture.key `old &&
    atom.kind == .atom && aliasStep.evidence.isNone)
  if e == .amendedcurrent then
    guard (atom.evidence.isNone && (db.atEdition (retiredFixture.key `old) e).toOption.isNone)
  else
    let origin ← (db.atEdition (retiredFixture.key `old) e).toOption
    let source ← (query origin `old.former).toOption
    guard (atom.evidence == some (evidence source) && atom.evidence.map (·.site.identity) != some s.record.site.identity)
  let reader ← db.modelWithOrigin
  guard ((reader (retiredFixture.key `useOld) e `missingAlias).toOption.isNone)
  return true).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (exampleLaw.key `earlier) e).toOption
  let hit ← (query s `earlier.aliasValue).toOption
  let [resolved] ← hit.cursor.semanticPayloadsWithOrigin.toOption | none
  let [ordinary] ← hit.cursor.semanticPayloads.toOption | none
  guard (resolved.value == ordinary)
  let [_,atom] := resolved.steps | none
  guard (atom.owner == exampleLaw.key `later)
  if e == .enactedinitial then guard atom.evidence.isNone
  else
    let t ← (db.atEdition (exampleLaw.key `later) e).toOption
    let cited ← (query t `later.termValue).toOption
    guard (atom.evidence == some (evidence cited))
  return true).getD false

-- A reviewed retired definition has logical provenance but no invented
-- current target position. A wrong owner cannot be inferred from spelling.
#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (retiredFixture.key `useOld) .amendedcurrent).toOption
  let hit ← (query s `useOld.sharedOffice).toOption
  let row ← (CnLawNormVerify.ReviewSyntaxFacts.reviewRow s).toOption
  let bundle ← (row.getObjVal? "grammarReview").toOption
  let facts ← (bundle.getObjVal? "facts").toOption
  let rows ← facts.getArr?.toOption
  let [origin] := rows.toList.filter (fun f => (f.getObjValAs? String "kind").toOption == some "definitionOrigin" && (f.getObjValAs? Nat "nodeId").toOption == some hit.id) | none
  let steps ← (origin.getObjVal? "definitionTrace").toOption
  let rows ← steps.getArr?.toOption
  let [_,atom] := rows.toList | none
  return (atom.getObjValAs? String "owner").toOption == some (retiredFixture.key `old).key &&
    (atom.getObjVal? "selectedEvidence").toOption == some Lean.Json.null).getD false


private def primarySystem : ObjectId := ⟨"fixture.system.primary"⟩
private def otherSystem : ObjectId := ⟨"fixture.system.other"⟩
private def categoryIdentity : ObjectId := ⟨"fixture.category.type"⟩
private def expectedCategory : ObjectRef := .category primarySystem categoryIdentity

#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (categoryFixture.key `useCategory) e).toOption
  let shared ← (query s `useCategory.sharedKind).toOption
  let selector ← (query s `useCategory.selector).toOption
  let neutral ← (query s `useCategory.neutral).toOption
  let wrong ← (query s `useCategory.wrongSystem).toOption
  let specific ← (query s `useCategory.wrongSpecific).toOption
  guard (shared.cursor.objectReference.toOption == some expectedCategory &&
    selector.cursor.objectReference.toOption == some expectedCategory && neutral.cursor.objectReference.toOption == some expectedCategory)
  let .error .wrongSource := shared.cursor.categoryKeyFor otherSystem | none
  guard ((shared.cursor.categoryKeyFor primarySystem).toOption == some categoryIdentity &&
    (neutral.cursor.categoryKeyFor primarySystem).toOption == some categoryIdentity &&
    shared.cursor.objectId.toOption.isNone && selector.cursor.objectId.toOption.isNone && neutral.cursor.objectId.toOption.isNone)
  guard (wrong.cursor.objectReference.toOption.isNone && specific.cursor.objectReference.toOption.isNone)
  let [value] ← shared.cursor.semanticPayloadsWithOrigin.toOption | none
  let [plain] ← shared.cursor.semanticPayloads.toOption | none
  guard (value.value == plain && plain.identity == some categoryIdentity && plain.referent == some expectedCategory)
  let [aliasStep,decl,system] := value.steps | none
  guard (aliasStep.owner == categoryFixture.key `useCategory && aliasStep.targetOwner == some (categoryFixture.key `declaration) &&
    decl.owner == categoryFixture.key `declaration && decl.kind == .categoryDeclaration && decl.targetOwner == some (categoryFixture.key `systems) &&
    system.owner == categoryFixture.key `systems && system.kind == .atom)
  if e == .amendedcurrent then
    guard (decl.evidence.isNone && (db.atEdition (categoryFixture.key `declaration) e).toOption.isNone)
  else
    let source ← (db.atEdition (categoryFixture.key `declaration) e).toOption
    let hit ← (query source `declaration.kind).toOption
    guard (decl.evidence == some (evidence hit))
  let holder : ObjectId := ⟨"fixture.person"⟩
  let life := Objects.RelationClaims.existenceRecord ⟨"fixture.life"⟩ holder (⟨fun (_ : Bool) => true⟩ : LegalModel.PropertyPeriod Bool) (.recorded s.record.site.source) true
  let period : LegalModel.PropertyPeriod Bool := ⟨fun x => x⟩
  let membership := fun sys kind answer => Objects.RelationClaims.classificationRecord ⟨"fixture.membership"⟩ sys holder kind period (.recorded s.record.site.source) answer
  let accept := fun (_ : Interpretation.Reading LawSource.SourceText) (_ : Bool) => true
  return expectedCategory.matchesAt holder [life] accept true == none &&
    expectedCategory.matchesAt holder [life,membership primarySystem categoryIdentity true] accept true == some true &&
    expectedCategory.matchesAt holder [life,membership primarySystem categoryIdentity true] accept false == none &&
    expectedCategory.matchesAt holder [life,membership otherSystem categoryIdentity true] accept true == none &&
    expectedCategory.matchesAt holder [life,membership primarySystem ⟨"fixture.wrong"⟩ true] accept true == none &&
    expectedCategory.matchesAt holder [life,membership primarySystem categoryIdentity false] accept true == some false &&
    expectedCategory.matchesAt holder [membership primarySystem categoryIdentity true] accept true == none).getD false

-- A dual payload cannot use one key as if it were a different category.
#guard (reconcileReferencePayload
  ⟨none,some categoryIdentity,some (.category primarySystem ⟨"fixture.wrong"⟩),none⟩
  ⟨none,none,some expectedCategory,none⟩).toOption.isNone

-- The exact category key projector never manufactures an object identity.
example (system key : ObjectId) : (ObjectRef.category system key).categoryKeyFor? system = some key := by
  simp [ObjectRef.categoryKeyFor?]


#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let selected ← (db.atEdition (chainFixture.key `consumer) e).toOption
  let consumer ← (query selected `consumer.consumerValue).toOption
  let relay ← (consumer.cursor.resolve `relay.relayTerm).toOption
  guard (relay.targetKey == chainFixture.key `relay &&
    relay.origin.id == (← (query relay.target `relay.relayValue).toOption).id)
  let cycle ← (db.atEdition (chainFixture.key `cycleA) e).toOption
  let cycleValue ← (query cycle `cycleA.cycleAValue).toOption
  let .error .conflict := cycleValue.cursor.semanticPayloads | none
  let .error .conflict := cycleValue.cursor.semanticPayloadsWithOrigin | none
  if e == .amendedcurrent then
    let .error .missingEvidence := consumer.cursor.semanticPayloads | none
    guard (consumer.cursor.objectReference.toOption.isNone &&
      relay.origin.identity.isNone && (relay.origin.resolve `seed.seedTerm).toOption.isNone)
  else
    let seed ← (relay.origin.resolve `seed.seedTerm).toOption
    let [ordinary] ← consumer.cursor.semanticPayloads.toOption | none
    let [traced] ← consumer.cursor.semanticPayloadsWithOrigin.toOption | none
    let [first,second] := traced.steps | none
    guard (ordinary == traced.value && ordinary.identity == some ⟨"fixture.chain"⟩ &&
      consumer.cursor.objectId.toOption == some ⟨"fixture.chain"⟩ &&
      relay.origin.identity == some ⟨"fixture.chain"⟩ &&
      first.kind == .citation && first.owner == chainFixture.key `consumer &&
      first.targetOwner == some relay.targetKey &&
      first.evidence.map (·.site) == some relay.target.record.site &&
      second.kind == .citation && second.owner == chainFixture.key `relay &&
      second.targetOwner == some seed.targetKey &&
      second.evidence.map (·.site) == some seed.target.record.site)
  return true).getD false


-- One logical owner and its term across disjoint source versions: the
-- selected edition, never a suffix in the name, supplies legal authority.
formalized_article versionedFixture retained_from .enactedinitial where
  | S provision.item source 11 "1" retained_from .enactedinitial through .enactedinitial
    | NOUN "first" export_term concept => model value : ObjectId := ⟨"fixture.first"⟩
    | PUNCT "."
  | S provision.item source 13 "2" retained_from .amendedcurrent
    | NOUN "current" export_term concept => model value : ObjectId := ⟨"fixture.current"⟩
    | PUNCT "."
  | S reader source 12 "1"
    | NOUN "term" => use_term versionedFixture.provision.item.concept as selectedValue
    | NOUN "alias" => model sharedValue := versionedFixture.provision.item.value
    | PUNCT "."

private def variantPin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let located : Option (ArticleId × String × Nat × String) :=
    if key == versionedFixture.key `reader then some (12,"1",1,"termalias.")
    else if key == versionedFixture.key `provision.item then
      if e == .enactedinitial then some (11,"1",1,"first.")
      else if e == .amendedcurrent then some (13,"2",2,"current.") else none
    else none
  let (article,p,n,text) ← located
  return ⟨key,⟨"fixture","versioned-digest",article,[n]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref article p text⟩

private def variantCorpus (key : ProvisionId) (ref : CnLaw.Edition.Reference) : Option Site := do
  let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
  variantPin key e

private def variantDb := registry editionFamily.reference? variantCorpus variantPin [versionedFixture]

#guard (show Option Bool from do
  let db ← variantDb.toOption
  let key := versionedFixture.key `provision.item
  let a ← (db.atEdition key .enactedinitial).toOption
  let b ← (db.atEdition key .amendedcurrent).toOption
  guard (a.record.site.identity == b.record.site.identity && a.ref != b.ref &&
    a.record.site.address == .paragraph "1" && b.record.site.address == .paragraph "2" &&
    a.record.site.position.article == .ordinary 11 && b.record.site.position.article == .ordinary 13 &&
    a.record.site.source.quotation == "first." && b.record.site.source.quotation == "current." &&
    !validate b a.record.site a.record.tree.rows)
  let .error .absent := db.atEdition key .amendedmiddle | none
  for e in editions do
    let citing ← (db.atEdition (versionedFixture.key `reader) e).toOption
    let citingTerm ← (query citing `reader.selectedValue).toOption
    let aliasHit ← (query citing `reader.sharedValue).toOption
    if e == .amendedmiddle then
      guard ((citingTerm.cursor.resolve `versionedFixture.provision.item.concept).toOption.isNone &&
        aliasHit.cursor.objectId.toOption.isNone)
    else
      let expected : ObjectId := if e == .enactedinitial then ⟨"fixture.first"⟩ else ⟨"fixture.current"⟩
      let origin ← (citingTerm.cursor.resolve `versionedFixture.provision.item.concept).toOption
      guard (origin.targetKey == key && origin.target.edition == e &&
        origin.origin.objectId.toOption == some expected && aliasHit.cursor.objectId.toOption == some expected &&
        (citingTerm.cursor.resolve `versionedFixture.provision.wrong.concept).toOption.isNone)
  let [first,_,_] := versionedFixture.sentences | none
  let duplicated := {versionedFixture with sentences := first :: versionedFixture.sentences}
  let .error .conflict := registry editionFamily.reference? variantCorpus variantPin [duplicated] | none
  let wrongPin := fun key e => (variantPin key e).map fun site => {site with identity := versionedFixture.key `reader}
  let wrong ← (registry editionFamily.reference? variantCorpus wrongPin [versionedFixture]).toOption
  guard ((wrong.atEdition key .enactedinitial).toOption.isNone)
  return true).getD false
