import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
namespace RetainedConditions
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "nominal-version-geometry" titled "Retained nominal condition geometry" where
  enacted ("initial", 20260101)
  amended ("second", 20270101)
  amended ("third", 20280101)
formalized_article fixture retained_from .enactedinitial where
  | S versioned source 1 "1"
      ({ conclusion := "Protection", scopeNote := "Actual categories", value := some protection })
    | NOUN "state" .nsubj => model actor : ObjectId := ⟨"fixture.state"⟩ => { explanation := "Actual actor." }
    | VERB "protect" => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Actual action." }
    | NOUN .obj model protection := NKind.duty
      | NOUN .adjunction .nmod
        | NOUN .any
          | NOUN condition firstHead as first
            | ADJ "individual" .amod => model firstKind : ObjectId := ⟨"fixture.individual"⟩ => { explanation := "Independent category." }
            | NOUN "economy" => model firstHead : ObjectId := ⟨"fixture.firstHead"⟩ => { explanation := "Category head." }
          | NOUN .conj retained_from .amendedsecond condition secondHead as second
            | PUNCT ","
            | ADJ "private" .amod => model secondKind : ObjectId := ⟨"fixture.private"⟩ => { explanation := "Independent category." }
            | NOUN "economy" => model secondHead : ObjectId := ⟨"fixture.secondHead"⟩ => { explanation := "Category head." }
          | NOUN .conj retained_from .amendedthird
            | PART "other", { explanation := "Open category.", value := .fromSyntax }
            | NOUN condition thirdHead as third
              | ADJ "non-public" .amod => model thirdKind : ObjectId := ⟨"fixture.nonpublic"⟩ => { explanation := "Independent category." }
              | NOUN "economy" => model thirdHead : ObjectId := ⟨"fixture.thirdHead"⟩ => { explanation := "Category head." }
        | PART "of", { explanation := "Ownership.", value := .fromSyntax }
        , { description := "Classes apply to both.", adjunctDistribution := .distributive }
      | ADJ .adjunction .amod condition lawful
        | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Actual qualification." }
        , { description := "Each object must be lawful.", adjunctDistribution := .distributive }
      | NOUN
        | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First object." }
        | CCONJ "and"
        | NOUN "interests" .conj => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "Second object." }
open CnLaw.Organization

private def variants := [Edition.enactedinitial, .amendedsecond, .amendedthird]

private def inputs := [[`firstHead, `lawful], [`firstHead, `secondHead, `lawful],
  [`firstHead, `secondHead, `thirdHead, `lawful]]

private def planAt (edition : Edition) :=
  (versioned.retainedSyntax edition).join.bind fun tree =>
    (tree.compileBoundConditions
      (evidence := (inferInstance : ConditionEvidence (ObjectId → FactStatus)))
      (withinClauseOf := some `RetainedConditions.versioned.protection)).toOption

#guard variants.zip inputs |>.all fun (edition, keys) =>
  (planAt edition).any fun plan => plan.inputs == keys

-- All three truth values, across each selected edition. Inactive
-- classifications do not contribute evidence or enter the condition plan.
private def states := [FactStatus.established, .negated, .undetermined]

#guard variants.all fun edition => states.all fun first => states.all fun second =>
  states.all fun third => states.all fun lawful =>
    (planAt edition).any fun plan =>
      plan.evaluate (fun object =>
        if object == versioned.firstHead then first
        else if object == versioned.secondHead then second
        else if object == versioned.thirdHead then third
        else if object == versioned.lawful then lawful
        else .undetermined) ==
      FactStatus.and (if edition == .enactedinitial then first
        else if edition == .amendedsecond then FactStatus.or first second
        else FactStatus.or (FactStatus.or first second) third) lawful

-- A condition's key is resolved only against the typed payload on its own
-- occurrence. Missing, wrong full name and ambiguous local name stay unresolved.
private def binding (name : Lean.Name) (object : ObjectId) : SourcePayloadBinding :=
  ⟨some name, some object, none, none⟩

private def checkedIdentity (key : Lean.Name) (payloads : List SourcePayloadBinding) :
    Option ObjectId :=
  ({ conditionInput := some key, payloads := payloads } : ClauseCategory ReviewTypeBinding).conditionObject

#guard checkedIdentity `owner.input [binding `owner.input ⟨"a"⟩] == some ⟨"a"⟩
#guard checkedIdentity `input [binding `owner.input ⟨"a"⟩] == some ⟨"a"⟩
#guard (checkedIdentity `other.input [binding `owner.input ⟨"a"⟩]).isNone
#guard (checkedIdentity `input [binding `owner.input ⟨"a"⟩, binding `other.input ⟨"b"⟩]).isNone
#guard (checkedIdentity `input [binding `owner.decoy ⟨"a"⟩]).isNone
#guard (checkedIdentity `input []).isNone

-- The same generated rule answers a factual case by its own source
-- members and their respective lawful evidence, not an authored list.
#guard variants.all fun edition =>
  (versioned.protection.queryAt edition).any fun query =>
    (query.evaluate (PartyQualifiedMemberCase.mk .established versioned.actor
      (fun object modifier =>
        if object == versioned.firstHead && modifier == versioned.firstKind then .established else .negated)
      (fun law member =>
        if law == versioned.lawful && member == versioned.rights then .established else .undetermined))).toOption ==
      some [(.duty, versioned.rights, .established), (.duty, versioned.interests, .undetermined)]

end RetainedConditions

namespace NativeTypedConditionEffect
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization
edition_family for registered "native-typed-condition-effect" titled "Typed condition effect" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S typedEffect source 1 "1"
      ({ conclusion := "Actual obligation.", scopeNote := "Only actual typed effects become rules.", value := some rule })
    | VERB "must" => model mode : NKind := .duty => { explanation := "Explicit modality." }
    | NOUN .obj model rule := typedEffect.mode
      | NOUN condition first
        | NOUN "licensed" => model first : ObjectId := ⟨"fixture.licensed"⟩ => { explanation := "Actual condition." }
      | NOUN retained_from .amendedlater condition second
        | NOUN "registered" => model second : ObjectId := ⟨"fixture.registered"⟩ => { explanation := "Added condition." }
    | PUNCT "."
  | S plainFunction source 2 "1"
      ({ conclusion := "Independent value.", scopeNote := "Condition marker does not change existing typed function into a norm.", value := some report })
    | NOUN model report := (fun s : FactStatus => s)
      | NOUN condition key
        | NOUN "category" => model key : ObjectId := ⟨"fixture.category"⟩ => { explanation := "Actual source condition." }
      | NOUN "later" retained_from .amendedlater
    | PUNCT "."
#guard [Edition.enactedinitial, .amendedlater].all fun edition =>
  (typedEffect.modelAt edition).any fun result =>
    result.expected.effect == .duty &&
    result.expected.activeStatus (.established, fun _ => .established) == .established
#guard (typedEffect.modelAt .amendedlater).any fun result =>
  result.expected.activeStatus (.established, fun k =>
    if k == `second then .negated else .established) == .negated
#guard [Edition.enactedinitial, .amendedlater].all fun edition =>
  (plainFunction.modelAt edition).any fun result =>
    [FactStatus.established, .negated, .undetermined].all fun s => result.expected s == s
end NativeTypedConditionEffect
