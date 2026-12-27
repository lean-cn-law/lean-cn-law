import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Model.ScopedMembers
import CnLaw.Kernel.Syntax.Tree.Projection
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Entity.Organization
import CnLaw.Kernel.Temporal.Query
import CnLaw.Kernel.Entity.ActorIdentityEvidence

/-! Executable example for the author guide. The rule and sources are synthetic. -/
namespace CnLaw.AuthorRelationExample

open CnLaw.Organization CnLaw.LegalModel CnLaw.Objects CnLaw.TemporalValidity

edition_family for registered "fixture-author-relation" titled "作者建模示例" where
  enacted ("2020-01-01", 20200101)

formalized_article exampleArticle retained_from .enacted2020 where
  | S acceptApplication source 1 "1"
    model scope : ((Instant : Type) → EditionClock Instant →
        TemporalRelation Instant ObjectId ObjectId ObjectId) :=
      (fun _ clock => ⟨acceptApplication.office, acceptApplication.process, acceptApplication.application,
        ⟨fun instant => exampleArticle.retainedWindow.statusAtInstant
          clock instant == .inForce⟩, .interpreted acceptApplication.reading, true⟩)
    | VERB
      | S
        | NOUN "凭证"
        | ADJ "齐备"
        | CCONJ "且"
        | ADP "在"
        | NOUN "有效期"
        | NOUN "内"
      | PUNCT "，"
      | S
        | NOUN "机关" =>
            model office : ObjectId := ⟨"example.office"⟩ =>
              { explanation := "", value := .term office }
        | VERB "受理" =>
            model process : ObjectId := ⟨"example.process"⟩ =>
              { explanation := "", value := .term process }
        | NOUN "申请" =>
            model application : ObjectId := ⟨"example.application"⟩ =>
              { explanation := "", value := .term application }
        , { description := "绑定受理的主体、行为和对象，不认定实际已发生。" }
      , { description := "把齐备和在有效期内都作为受理条件。"
          formalization := fun node =>
            model conditions : FactStatus → FactStatus → FactStatus :=
              FactStatus.and => node }
    | PUNCT "。"

#guard (acceptApplication.model Bool).quotation == "凭证齐备且在有效期内，机关受理申请。"
#guard acceptApplication.conditions .established .established == .established
#guard acceptApplication.conditions .negated .established == .negated
#guard acceptApplication.conditions .established .negated == .negated
#guard acceptApplication.conditions .established .undetermined == .undetermined
#guard acceptApplication.conditions .undetermined .established == .undetermined

-- Bind the three coordinates in one query. The clock is provided by the caller.
private def query (who action what : ObjectId) (inside : Bool) : Option Bool :=
  let scope := acceptApplication.scope Bool { legalDay := fun t => if t then 20200101 else 20191231 }
  TemporalRelation.uniqueTruthAt [scope] (fun _ _ => true) who action what inside

#guard query acceptApplication.office acceptApplication.process acceptApplication.application true == some true
#guard query ⟨"other.office"⟩ acceptApplication.process acceptApplication.application true == none
#guard query acceptApplication.office ⟨"other.action"⟩ acceptApplication.application true == none
#guard query acceptApplication.office acceptApplication.process ⟨"other.object"⟩ true == none
#guard query acceptApplication.office acceptApplication.process acceptApplication.application false == none

/-- Check the actual query, not just the condition function or the annotation.
None means the coordinates or legal window do not match this rule. -/
private def acceptance (who : ObjectId) (inside : Bool)
    (ready valid : FactStatus) : Option FactStatus := do
  let applies ← query who ⟨"example.process"⟩ ⟨"example.application"⟩ inside
  if applies then some (acceptApplication.conditions ready valid) else none

-- The expected results are written from the sentence, not from the model.
#guard acceptance ⟨"example.office"⟩ true .established .established == some .established
#guard acceptance ⟨"example.office"⟩ true .negated .established == some .negated
#guard acceptance ⟨"example.office"⟩ true .established .negated == some .negated
#guard acceptance ⟨"example.office"⟩ true .undetermined .established == some .undetermined
#guard acceptance ⟨"example.office"⟩ true .established .undetermined == some .undetermined
#guard acceptance ⟨"other.office"⟩ true .established .established == none
#guard acceptance ⟨"example.office"⟩ false .established .established == none

-- The source coordinates define the sibling items. The first item keeps the
-- archive's label, while the second begins directly with a meaningful word.
open CnLaw.Syntax

private instance : NumberedSentence Unit SourcePayloadBinding (List (String × List SourcePayloadBinding)) where
  conclusion := "Synthetic numbered source"
  scopeNote := "Exact source coordinates, optional printed labels"
  evaluate _ _ source := some (source.items.map fun (label, node) =>
    (label, node.values.filterMap (·.binding)))

formalized_article numberedArticle retained_from .enacted2020 source 2 where
  | S numbered source "1"
    | VERB as entries
      | VERB source 2 "1[1].1"
        | PUNCT "a)"
        | VERB "accept" =>
            model first : ObjectId := ⟨"example.accept"⟩ => { explanation := "Synthetic action." }
      | VERB source 2 "1[1].2"
        | VERB "reject" =>
            model second : ObjectId := ⟨"example.reject"⟩ => { explanation := "Synthetic action." }

#guard ((numbered.modelAt .enacted2020).map (fun model =>
  model.expected.map (fun (label, payloads) => (label, payloads.map (·.identity))))) ==
    some [("a)", [some ⟨"example.accept"⟩]), ("", [some ⟨"example.reject"⟩])]

-- The untyped named group has heterogeneous independent source meanings.
-- No author role sum or guessed coercion chooses between these payloads.
formalized_article heterogeneousNumberedArticle retained_from .enacted2020 source 3 where
  | S mixedNumbered source "1"
    | VERB as entries
      | VERB source 3 "1[1].1"
        | VERB "act" =>
            model firstAct : ObjectId := ⟨"example.accept"⟩ => { explanation := "" }
        | NOUN "target" =>
            model targetRef : ObjectRef := (.category ⟨"example.classification"⟩ ⟨"example.category"⟩) => { explanation := "" }
      | NOUN source 3 "1[1].2"
        | DET "other" =>
            model openness : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "" }
        | NOUN "items" =>
            model remaining : ObjectId := ⟨"example.remaining"⟩ => { explanation := "" }

#guard (mixedNumbered.modelAt .enacted2020).any fun model =>
  match model.expected with
  | [(_, [act, target]), (_, [extent, remainder])] =>
    act.identity == some ⟨"example.accept"⟩ &&
    target.referent == some (.category ⟨"example.classification"⟩ ⟨"example.category"⟩) &&
    extent.meaning == some (.enumerationExtent .nonExhaustive) &&
    remainder.identity == some ⟨"example.remaining"⟩
  | _ => false

-- The generated phrase query uses exactly the same heterogeneous source data
-- as the enclosing sentence, without a separate homogeneous selection.
#guard (mixedNumbered.entries.queryAt .enacted2020).any fun query =>
  (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
    let payloads := selected.model.expected.items.map fun (label, item) =>
      (label, item.values.filterMap (·.binding))
    selected.model.expected.origin.isSome &&
      (mixedNumbered.modelAt .enacted2020).any (fun sentence => sentence.expected == payloads)

-- The governing verb, target and an expressly open remainder are determined
-- by the actual source tree. Identical verbs in different clauses retain
-- different target occurrences, not a hand-written role union.
formalized_article nativeAuthorityArticle retained_from .enacted2020 source 4 where
  | S nativeAuthority source "1"
    | PROPN "council" =>
        model council : ObjectRef := (.object ⟨"example.council"⟩) => { explanation := "" }
    | VERB
      | VERB "exercise" =>
          model exercise : ObjectId := ⟨"example.exercise"⟩ => { explanation := "" }
      | NOUN "powers" => model modality : CnLaw.NKind := .power => { explanation := "" }
      | PUNCT ":"
      | VERB as items
        | VERB source 4 "1[1].1"
          | PUNCT "a)"
          | VERB
            | VERB .contrast
              | VERB "perform" .compound
                , { explanation := "Grammatical support without an independent action." }
              | VERB
                | VERB "approve" => model approveFirst : ObjectId := ⟨"example.approve"⟩ => { explanation := "" }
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
            | VERB "approve" => model approveSecond : ObjectId := ⟨"example.approve"⟩ => { explanation := "" }
          | CCONJ "and"
          | VERB .conj
            | ADP .adjunction .obl
              | ADP "concerning" => model themeRole : ArgumentStructure.ThetaRole := .theme => { explanation := "" }
              | NOUN "law" .obl => model themeLaw : ObjectId := ⟨"example.law"⟩ => { explanation := "" }
            | VERB "amend" => model amendLaw : ObjectId := ⟨"example.amend"⟩ => { explanation := "" }
        | VERB source 4 "1[1].2"
          | PUNCT "b)"
          | NOUN
            | DET "other" .det =>
                model enumeration : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "" }
            | NOUN "powers" => model remainder : ObjectId := ⟨"example.remainder"⟩ => { explanation := "" }

#guard (nativeAuthority.modelAt .enacted2020).any fun model =>
  match model.expected.items with
  | [("a)", .governed [first, second, third]), ("b)", .openClause basis _)] =>
    first.actions == [⟨"example.approve"⟩] && second.actions == first.actions &&
    (first.target.values.filterMap (fun n => n.binding.bind (·.identity))) ==
      [⟨"example.first"⟩, ⟨"example.additional"⟩] &&
    (second.target.values.filterMap (fun n => n.binding.bind (·.identity))) == [⟨"example.second"⟩] &&
    third.actions == [⟨"example.amend"⟩] &&
    (third.target.values.filterMap (fun n => n.binding.bind (·.identity))) == [⟨"example.law"⟩] &&
    third.sourceFrames.any (fun f => f.arguments.any (fun a => a.role == .obl)) &&
    first.restrictions.length == 1 && second.restrictions.isEmpty && third.restrictions.isEmpty &&
    first.sourceFrames.any (fun f => f.modality? == some .prohibition &&
      f.predicate == some ⟨"example.violate"⟩) &&
    first.conditions.isEmpty &&
    basis == ⟨"example.remainder"⟩
  | _ => false

-- Keep the selected payloads unchanged while mutating only one actual
-- dependency. A misplaced target or determiner must not be accepted.
#guard (nativeAuthority.items.queryAt .enacted2020).any fun query =>
  let mutate := fun (slot : Lean.Name) (role : UD.DepRel) =>
    RoseTree.map (fun label => match label with
      | .terminal category word =>
        .terminal (if category.anchor.any (fun anchor => anchor.slot == slot) then
          { category with dependency := some role } else category) word
      | other => other) query.tree
  (ClauseTree.numberedGovernedItems? query.tree query.value).isSome &&
  (ClauseTree.numberedGovernedItems? (mutate `targetSecond .obl) query.value).isNone &&
  (ClauseTree.numberedGovernedItems? (mutate `enumeration .amod) query.value).isNone &&
  (ClauseTree.numberedGovernedItems? (mutate `themeLaw .obj) query.value).isNone

-- The typed prohibition is not enough to manufacture its scope: the
-- contrast linking endpoints must remain the actual distinct clauses.
#guard (nativeAuthority.items.queryAt .enacted2020).any fun query =>
  let change := fun (f : Option Nat → Option Nat → Option (Clause.Linking × Option Nat × Option Nat)) =>
    RoseTree.map (fun label => match label with
      | .phrase cat kind =>
        let link := match cat.link with
          | some (.contrast, support, focus) => f support focus
          | other => other
        .phrase { cat with link } kind
      | other => other) query.tree
  (ClauseTree.numberedGovernedItems? (change (fun _ _ => none)) query.value).isNone &&
  (ClauseTree.numberedGovernedItems? (change (fun support _ => some (.contrast, support, support))) query.value).isNone

-- Even if a target still has another bound member, the native frame
-- requires every actual member and the exact typed occurrence.
#guard (nativeAuthority.items.queryAt .enacted2020).any fun query =>
  let change := fun (alter : SourcePayloadBinding → Option SourcePayloadBinding) =>
    { query.value with items := query.value.items.map fun (label, item) =>
      (label, RoseTree.map (fun node =>
        if node.binding.any (fun payload => payload.identity == some ⟨"example.additional"⟩) then
          { node with binding := node.binding.bind alter } else node) item) }
  (ClauseTree.numberedGovernedItems? query.tree (change (fun _ => none))).isNone &&
  (ClauseTree.numberedGovernedItems? query.tree
    (change (fun payload => some { payload with declaration := some `incorrectOccurrence }))).isNone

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
open CnLaw.Objects CnLaw.TemporalValidity CnLaw.LegalModel

#guard
  let subject := acceptApplication.office
  let reading := acceptApplication.reading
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
  evidence.classificationAt subject (.category system category) == some true &&
    evidence.classificationAt subject (.category other category) == some false &&
    evidence.classificationAt subject (.category ⟨"fixture.unknown-system"⟩ category) == none &&
    evidence.classificationAt subject (.object subject) == none &&
    evidence.classificationAt subject .unidentified == none &&
    ({ evidence with instant := false }).classificationAt subject (.category system category) == none &&
    ({ evidence with definitions := [⟨key, [reading, reading], []⟩] }).classificationAt subject (.category system category) == none

end CnLaw.AuthorRelationExample.TypedClassification
