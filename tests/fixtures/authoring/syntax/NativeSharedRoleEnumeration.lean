import tests.fixtures.authoring.support.StaticSourceFixture
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Enumeration
import CnLaw.Kernel.Syntax.Tree.Audit

namespace SharedAdjunctNativeControls
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel CnLaw.Organization CnLaw.Objects
open AuthoringFixtureSupport (archive field selectedEdit)

namespace Local
edition_family for registered "native-shared-role-controls" titled "Synthetic role and enumeration controls" where
  enacted ("2020-01-01", 20200101)

formalized_article scopePayloadFixture retained_from .enacted2020 where
  | S scopedPredicate source 923 "1" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.scopeActor"⟩ => { explanation := "Subject." }
    | VERB as predicate
      | ADV "each" .advmod => model scope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
          { explanation := "An independently specified quantifier." }
      | ADV "carefully" .advmod => model manner : ObjectId := ⟨"fixture.manner"⟩ =>
          { explanation := "Manner, not quantification." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.scopeAct"⟩ => { explanation := "Action." }
      | NOUN .obj
        | PART "what", { explanation := "Nominalizer." }
        | AUX "can" => model capability : ObjectId := ⟨"fixture.capability"⟩ =>
            { explanation := "The actual nominalized concept." }
  | S modalScope source 923 "2" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.modalActor"⟩ => { explanation := "Subject." }
    | VERB "must" => model modal : CnLaw.NKind := .duty => { explanation := "Expressly modeled duty." }
    | VERB "act" .xcomp => model act : ObjectId := ⟨"fixture.modalAct"⟩ => { explanation := "Action." }

private def quantifier (meaning : SourceAtomicMeaning) : Bool :=
  match meaning with
  | .quantifier _ | .relationalEffect _ (some _) => true
  | _ => false

private def scopeCheck : Bool := (show Option Bool from do
  let key := scopePayloadFixture.key `scopedPredicate
  let modalKey := scopePayloadFixture.key `modalScope
  let db ← archive [scopePayloadFixture] articlePreparedWindows.referenceFor? articleOrdinals.editions
    (fun k _ => if k == key then some (923,"1","actoreachcarefullyactwhatcan")
      else if k == modalKey then some (923,"2","actormustact") else none)
  let s ← (db.atEdition key .enacted2020).toOption
  let owner ← field s `scopedPredicate.predicate
  let scope ← field s `scopedPredicate.scope
  let manner ← field s `scopedPredicate.manner
  let capability ← field s `scopedPredicate.capability
  let frame ← owner.owningPredicateContent.toOption
  let some (actual,binding) ← (frame.uniqueRoleMeaning .advmod quantifier).toOption | none
  let obj ← frame.object
  guard (actual.id == scope.id && binding.declaration == some `scopedPredicate.scope &&
    binding.meaning == some (.quantifier .universal) && binding.identity.isNone && binding.referent.isNone &&
    (← obj.nominalHead.toOption).id == capability.id &&
    capability.objectId.toOption == some ⟨"fixture.capability"⟩)
  let moved ← selectedEdit s (fun i row => if i == scope.id then {row with grammar.dependency := some .amod} else row)
  let movedS ← (moved.atEdition key .enacted2020).toOption
  let movedFrame ← (← field movedS `scopedPredicate.predicate).owningPredicateContent.toOption
  guard ((movedFrame.uniqueRoleMeaning .advmod quantifier).toOption.any Option.isNone)
  let some (newScope,newBinding) ← (movedFrame.uniqueRoleMeaning .amod quantifier).toOption | none
  guard (newScope.id == scope.id && newBinding == binding)
  let dup ← selectedEdit s (fun i row => if i == manner.id then
    {row with value := row.value.map fun values => values.map fun b =>
      if b.declaration == some `scopedPredicate.manner then
        {b with identity := none, meaning := some (.quantifier .universal)} else b}
    else row)
  let dupS ← (dup.atEdition key .enacted2020).toOption
  let duplicateFrame ← (← field dupS `scopedPredicate.predicate).owningPredicateContent.toOption
  let .error .conflict := duplicateFrame.uniqueRoleMeaning .advmod quantifier | none
  let m ← (db.atEdition modalKey .enacted2020).toOption
  let modal ← field m `modalScope.modal
  let act ← field m `modalScope.act
  guard (modal.modality == some .duty && modal.identity.isNone && (modal.parent?.bind (fun parent => (parent.role .xcomp).map (·.id))) == some act.id &&
    act.node.row.grammar.dependency == some .xcomp && act.objectId.toOption == some ⟨"fixture.modalAct"⟩)
  return true).getD false
#guard scopeCheck

formalized_article enumerationFixture retained_from .enacted2020 where
  | S aspectsOpen source 933 "1"
    | NOUN as range
      | NOUN .nmod
        | NOUN "first" => model first : ObjectId := ⟨"fixture.enumFirst"⟩ => { explanation := "Listed." }
        | CCONJ "and", { explanation := "Coordination." }
        | NOUN "second" .conj => model second : ObjectId := ⟨"fixture.enumSecond"⟩ => { explanation := "Listed." }
      | PART "etc" .det => model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "Not exhaustive." }
      | NOUN "aspect" => model aspect : ObjectId := ⟨"fixture.enumAspect"⟩ => { explanation := "Actual scope." }
  | S aspectsClosed source 933 "2"
    | NOUN as range
      | NOUN .nmod
        | NOUN "first" => model first : ObjectId := ⟨"fixture.enumFirst"⟩ => { explanation := "Listed." }
        | CCONJ "and", { explanation := "Coordination." }
        | NOUN "second" .conj => model second : ObjectId := ⟨"fixture.enumSecond"⟩ => { explanation := "Listed." }
      | PART "only" .det => model extent : CnLaw.Interpretation.EnumerationExtent := .exhaustive => { explanation := "Exhaustive." }
      | NOUN "aspect" => model aspect : ObjectId := ⟨"fixture.enumAspect"⟩ => { explanation := "Actual scope." }
formalized_article nestedEnumerationFixture retained_from .enacted2020 where
  | S nestedAspects source 934 "1"
    | NOUN as range
      | NOUN .nmod
        | NOUN .nmod
          | NOUN "politics" => model politics : ObjectId := ⟨"fixture.nestedPolitics"⟩ => { explanation := "Listed." }
          | CCONJ "and", { explanation := "Coordination." }
          | NOUN "culture" .conj => model culture : ObjectId := ⟨"fixture.nestedCulture"⟩ => { explanation := "Listed." }
        | NOUN "life" => model life : ObjectId := ⟨"fixture.nestedLife"⟩ => { explanation := "Inner governed head." }
      | PART "etc" .det => model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "Open, no automatic membership." }
      | NOUN "aspect" => model aspect : ObjectId := ⟨"fixture.nestedAspect"⟩ => { explanation := "Actual outer category." }
  | S postfixAspects source 934 "3"
    | NOUN as range
      | NOUN .nmod
        | NOUN
          | NOUN "politics" => model politics : ObjectId := ⟨"fixture.nestedPolitics"⟩ => { explanation := "Listed." }
          | CCONJ "and"
          | NOUN "culture" .conj => model culture : ObjectId := ⟨"fixture.nestedCulture"⟩ => { explanation := "Listed." }
        | PART "etc" .det => model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "Attached to the listed modifier." }
      | NOUN "aspect" => model aspect : ObjectId := ⟨"fixture.nestedAspect"⟩ => { explanation := "Actual outer category." }
-- Same extent at two genuine occurrences, no duplicate-source alias.
formalized_article duplicateEnumeration retained_from .enacted2020 where
  | S duplicateExtent source 934 "2"
    | NOUN as range
      | NOUN .nmod
        | NOUN "first" => model first : ObjectId := ⟨"fixture.enumFirst"⟩ => { explanation := "Distinct actual source occurrence." }
        | CCONJ "and"
        | NOUN "second" .conj => model second : ObjectId := ⟨"fixture.enumSecond"⟩ => { explanation := "Distinct actual source occurrence." }
      | PART "etc" .det => model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "Distinct actual source occurrence." }
      | PART "etc" .det => model duplicate : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "Distinct actual source occurrence." }
      | NOUN "aspect" => model aspect : ObjectId := ⟨"fixture.enumAspect"⟩ => { explanation := "Distinct actual source occurrence." }

private def enumerationCheck : Bool := (show Option Bool from do
  let opened := enumerationFixture.key `aspectsOpen
  let closed := enumerationFixture.key `aspectsClosed
  let nested := nestedEnumerationFixture.key `nestedAspects
  let trailingKey := nestedEnumerationFixture.key `postfixAspects
  let duplicate := duplicateEnumeration.key `duplicateExtent
  let db ← archive [enumerationFixture,nestedEnumerationFixture,duplicateEnumeration]
    articlePreparedWindows.referenceFor? articleOrdinals.editions
    (fun k _ => if k == opened then some (933,"1","firstandsecondetcaspect")
      else if k == closed then some (933,"2","firstandsecondonlyaspect")
      else if k == nested then some (934,"1","politicsandculturelifeetcaspect")
      else if k == trailingKey then some (934,"3","politicsandcultureetcaspect")
      else if k == duplicate then some (934,"2","firstandsecondetcetcaspect") else none)
  let s ← (db.atEdition opened .enacted2020).toOption
  let root ← field s `aspectsOpen.range
  let e ← root.enumeration.toOption
  let marker ← field s `aspectsOpen.extent
  let first ← field s `aspectsOpen.first
  let second ← field s `aspectsOpen.second
  guard (e.extentSource.id == marker.id && e.members.map (·.occurrence) == [first.id,second.id] &&
    e.members.map (·.identity) == [⟨"fixture.enumFirst"⟩,⟨"fixture.enumSecond"⟩] &&
    e.scope.identity == ⟨"fixture.enumAspect"⟩)
  let closedS ← (db.atEdition closed .enacted2020).toOption
  let c ← (← field closedS `aspectsClosed.range).enumeration.toOption
  guard ([FactStatus.established,.negated,.undetermined].all fun extra =>
    e.membership ⟨"fixture.enumFirst"⟩ (fun _ _ => extra) == .established &&
    e.membership ⟨"fixture.otherAspect"⟩ (fun scope candidate =>
      if scope == ⟨"fixture.enumAspect"⟩ && candidate == ⟨"fixture.otherAspect"⟩ then extra else .undetermined) == extra &&
    c.membership ⟨"fixture.otherAspect"⟩ (fun _ _ => extra) == .negated)
  let wrong ← selectedEdit s (fun i row => if i == marker.id then {row with grammar.dependency := some .obj} else row)
  let wrongS ← (wrong.atEdition opened .enacted2020).toOption
  guard (((← field wrongS `aspectsOpen.range).enumeration.toOption).isNone)
  let nestedS ← (db.atEdition nested .enacted2020).toOption
  let n ← (← field nestedS `nestedAspects.range).enumeration.toOption
  guard (n.members.map (·.identity) == [⟨"fixture.nestedPolitics"⟩,⟨"fixture.nestedCulture"⟩] &&
    n.scope.identity == ⟨"fixture.nestedAspect"⟩ &&
    n.membership ⟨"fixture.nestedPolitics"⟩ (fun _ _ => .negated) == .established &&
    n.membership ⟨"fixture.nestedLife"⟩ (fun _ _ => .undetermined) == .undetermined &&
    n.membership ⟨"fixture.additionalAspect"⟩ (fun scope candidate =>
      if scope == ⟨"fixture.nestedAspect"⟩ && candidate == ⟨"fixture.additionalAspect"⟩ then .established else .undetermined) == .established)
  let postfixS ← (db.atEdition trailingKey .enacted2020).toOption
  let post ← (← field postfixS `postfixAspects.range).enumeration.toOption
  let mark ← field postfixS `postfixAspects.extent
  guard (post.extentSource.id == mark.id && post.members.map (·.identity) == n.members.map (·.identity) &&
    post.scope.identity == n.scope.identity && [FactStatus.established,.negated,.undetermined].all (fun fact =>
      post.membership ⟨"fixture.additionalAspect"⟩ (fun _ _ => fact) == fact))
  let bad ← selectedEdit postfixS (fun i row => if i == mark.id then {row with grammar.dependency := some .obj} else row)
  let badS ← (bad.atEdition trailingKey .enacted2020).toOption
  guard (((← field badS `postfixAspects.range).enumeration.toOption).isNone)
  let d ← (db.atEdition duplicate .enacted2020).toOption
  return ((← field d `duplicateExtent.range).enumeration.toOption).isNone).getD false
#guard enumerationCheck
end Local

namespace Shared
edition_family for registered "native-shared-predicate-role" titled "Synthetic shared predicate roles" where
  enacted ("initial", 20200101)
  amended ("later", 20210101)

formalized_article sharedPredicateRoles retained_from .enactedinitial where
  | S sharedRoles source 995 "1"
      ({ conclusion := "Actual roles.", scopeNote := "Only selected syntax." })
    | NOUN .nsubj
      | NOUN "agency" => model actor : ObjectId := ⟨"fixture.sharedRole.actor"⟩ => { explanation := "Actual subject." }
      | CCONJ "and" retained_from .amendedlater
      | NOUN "board" .conj retained_from .amendedlater => model category : ObjectRef := (.category ⟨"fixture.sharedRole.classes"⟩ ⟨"fixture.sharedRole.board"⟩) => { explanation := "Actual category." }
    | VERB as frames
      | ADV .adjunction .advmod
        | ADV "each" => model scope : RelationalNormEffect := ⟨.procedure, some .universal⟩ => { explanation := "Shared quantifier." }
        , { description := "Each actual predicate.", adjunctDistribution := .distributive }
      | VERB
        | ADP .adjunction .obl
          | ADP "by", { explanation := "Actual oblique." }
          | NOUN "council" .obl => model council : ObjectId := ⟨"fixture.sharedRole.council"⟩ => { explanation := "Actual endpoint." }
        | VERB "created" => model created : ObjectId := ⟨"fixture.sharedRole.created"⟩ => { explanation := "Creation." }
      | CCONJ "and"
      | VERB .conj
        | PRON "it" .obl => model referred := sharedRoles.council => { explanation := "Same actual endpoint reference." }
        | VERB "answer" => model answer : ObjectId := ⟨"fixture.sharedRole.answer"⟩ => { explanation := "Accountability." }

private def check (e : Edition) : Bool := (show Option Bool from do
  let key := sharedPredicateRoles.key `sharedRoles
  let db ← archive [sharedPredicateRoles] articlePreparedWindows.referenceFor? articleOrdinals.editions
    (fun k version => if k == key then some (995,"1",
      if version == .amendedlater then "agencyandboardeachbycouncilcreatedanditanswer"
      else "agencyeachbycouncilcreatedanditanswer") else none)
  let s ← (db.atEdition key e).toOption
  let created ← field s `sharedRoles.created
  let answer ← field s `sharedRoles.answer
  let scope ← field s `sharedRoles.scope
  let council ← field s `sharedRoles.council
  let pronoun ← field s `sharedRoles.referred
  guard (council.id != pronoun.id && council.objectId.toOption == some ⟨"fixture.sharedRole.council"⟩ &&
    pronoun.objectId.toOption == council.objectId.toOption &&
    pronoun.node.row.grammar.references.any (fun link => match link with
      | .alias declaration target _ => declaration == `sharedRoles.referred && target == `sharedRoles.council
      | _ => false))
  for verb in [created,answer] do
    let frame ← (verb.predicateContentFor none).toOption
    let subject ← frame.subject
    let members ← subject.nominalSelections.toOption
    let refs ← members.mapM (fun m => m.head.objectReference.toOption)
    guard (refs == if e == .amendedlater then [.object ⟨"fixture.sharedRole.actor"⟩,
      .category ⟨"fixture.sharedRole.classes"⟩ ⟨"fixture.sharedRole.board"⟩]
      else [.object ⟨"fixture.sharedRole.actor"⟩])
    let some (source,binding) ← (frame.uniqueRoleMeaning .advmod (fun v => match v with
      | .relationalEffect .procedure (some .universal) => true
      | _ => false)).toOption | none
    guard (source.id == scope.id && binding.declaration == some `sharedRoles.scope &&
      binding.meaning == some (.relationalEffect .procedure (some .universal)))
    let [oblique] := frame.obliques | none
    let actual ← if oblique.node.row.grammar.adjunction then (oblique.adposition .obl).map (·.2)
      else some oblique
    guard (actual.objectId.toOption == council.objectId.toOption &&
      actual.id == if verb.id == created.id then council.id else pronoun.id)
  return true).getD false
#guard articleOrdinals.editions.all check
end Shared
end SharedAdjunctNativeControls
