import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Core
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
namespace RetainedConditions
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel
edition_family for registered "nominal-version-geometry" titled "Retained nominal condition geometry" where
  enacted ("initial", 20260101)
  amended ("second", 20270101)
  amended ("third", 20280101)
formalized_article fixture retained_from .enactedinitial where
  | S versioned source 1 "1"
    | NOUN "state" .nsubj => model actor : ObjectId := ⟨"fixture.state"⟩ => { explanation := "Actual actor." }
    | VERB "protect" => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Actual action." }
    | NOUN .obj as protection model ruleKind : NKind := .duty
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
            | PART "other", { explanation := "Open category." }
            | NOUN condition thirdHead as third
              | ADJ "non-public" .amod => model thirdKind : ObjectId := ⟨"fixture.nonpublic"⟩ => { explanation := "Independent category." }
              | NOUN "economy" => model thirdHead : ObjectId := ⟨"fixture.thirdHead"⟩ => { explanation := "Category head." }
        | PART "of" .case, { explanation := "Ownership." }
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

private def versionKey := fixture.key `versioned
private def pin (key : ProvisionId) (edition : Edition) : Option Site := do
  guard (key == versionKey)
  let ref ← editionFamily.reference? edition
  let quotation := "stateprotectindividualeconomy" ++
    (if edition == .enactedinitial then "" else ",privateeconomy") ++
    (if edition == .amendedthird then "othernon-publiceconomy" else "") ++
    "oflawfulrightsandinterests"
  return ⟨key,⟨"fixture","fixture-digest",1,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref 1 "1" quotation⟩

private def registry? : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun key r =>
    (variants.find? fun e => editionFamily.reference? e == some r).bind (pin key))
    pin [fixture]).toOption

private def planAt (edition : Edition) : Option (ConditionFormula × List Lean.Name) := do
  let db ← registry?
  let source ← (db.atEdition versionKey edition).toOption
  let root ← (query source `versioned.protection).toOption
  let (plan, bindings) ← root.conditionInputs.toOption
  let expected := (inputs[if edition == .enactedinitial then 0 else if edition == .amendedsecond then 1 else 2]!)
  guard (bindings.map (fun x => x.name.getString!) == expected.map Lean.Name.getString!)
  guard (plan.inputs == bindings.map (·.name) &&
    bindings.all (fun x => x.owner.node.start ≤ x.binding.id && x.binding.id ≤ x.owner.id))
  let formula ← (interpretFormula root).toOption
  guard (formula.2 == plan.inputs)
  return formula

#guard variants.zip inputs |>.all fun (edition, keys) =>
  (planAt edition).any fun plan => plan.2.map Lean.Name.getString! == keys.map Lean.Name.getString!

-- Exact selected formula, not a sample of its factual input domain.
-- interpret_eq_formula proves the original query agrees on arbitrary
-- observations (including facts about inactive historical branches).
private def expectedFormula (edition : Edition) : ConditionFormula :=
  let a := ConditionFormula.atom `versioned.firstHead
  let b := ConditionFormula.atom `versioned.secondHead
  let c := ConditionFormula.atom `versioned.thirdHead
  .conjunction (if edition == .enactedinitial then a
    else if edition == .amendedsecond then .disjunction a b
    else .disjunction (.disjunction a b) c) (.atom `versioned.lawful)

#guard variants.all fun edition => (planAt edition).any fun plan =>
  decide (plan.1 = expectedFormula edition)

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

-- The native rule owns the actual member and qualification source. No
-- author-defined member list or condition callback claims source identity.
private def memberCheck (edition : Edition) : Option Bool := do
  let db ← registry?
  let source ← (db.atEdition versionKey edition).toOption
  let rule ← (query source `versioned.protection).toOption
  let verb ← (query source `versioned.protect).toOption
  let frame ← verb.cursor.predication.toOption
  let subject ← frame.subject.nominalHead.toOption
  let party ← subject.objectId.toOption
  let targets ← frame.targets.toOption
  let (plan,bindings) ← rule.conditionInputs.toOption
  let modality ← rule.cursor.modality
  guard (party == ⟨"fixture.state"⟩ && modality == .duty && plan.inputs == bindings.map (·.name))
  let reports ← targets.mapM fun t => do
    let member ← t.head.objectId.toOption
    let known ← bindings.mapM fun b => do
      let identity ← b.binding.objectId.toOption
      let observation ← if identity == ⟨"fixture.lawful"⟩ then
        pure (if member == ⟨"fixture.rights"⟩ then FactStatus.established else .undetermined)
      else do
        let (head,qualifications) ← b.owner.qualifiedConditionObject.toOption
        let [edge] := qualifications.filter (·.relation == .amod) | none
        guard (head.identity == identity)
        pure (if identity == ⟨"fixture.firstHead"⟩ && edge.member.identity == ⟨"fixture.individual"⟩
          then FactStatus.established else .negated)
      return (b.name,observation)
    -- Every member interprets its actual local/shared conditions.
    let values : Facts := fun key => (known.lookup key).getD .undetermined
    let assessment ← (t.conditionAssessment values).toOption
    guard (assessment.status == plan.evaluate values)
    return (modality,member,assessment.status)
  return reports == [(.duty,⟨"fixture.rights"⟩,.established),
    (.duty,⟨"fixture.interests"⟩,.undetermined)]

#guard variants.all fun edition => (memberCheck edition).getD false

end RetainedConditions

namespace NativeTypedConditionEffect
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
edition_family for registered "native-typed-condition-effect" titled "Typed condition effect" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S typedEffect source 1 "1"
    | VERB "must" => model mode : NKind := .duty => { explanation := "Explicit modality." }
    | NOUN .obj as rule
      | NOUN condition first
        | NOUN "licensed" => model first : ObjectId := ⟨"fixture.licensed"⟩ => { explanation := "Actual condition." }
      | NOUN retained_from .amendedlater condition second
        | NOUN "registered" => model second : ObjectId := ⟨"fixture.registered"⟩ => { explanation := "Added condition." }
    | PUNCT "."
  | S plainFunction source 2 "1"
    | NOUN as report
      | NOUN condition key
        | NOUN "category" => model key : ObjectId := ⟨"fixture.category"⟩ => { explanation := "Actual source condition." }
      | NOUN "later" retained_from .amendedlater
    | PUNCT "."
private def obligationKey := fixture.key `typedEffect
private def reportKey := fixture.key `plainFunction
private def variants := [Edition.enactedinitial,.amendedlater]
private def pin (key : ProvisionId) (edition : Edition) : Option Site := do
  let ref ← editionFamily.reference? edition
  let article : ArticleId ← if key == obligationKey then some 1 else if key == reportKey then some 2 else none
  let quotation := if article == 1 then "mustlicensed" ++
      (if edition == .enactedinitial then "." else "registered.")
    else "category" ++ (if edition == .enactedinitial then "." else "later.")
  return ⟨key,⟨"fixture","fixture-digest",article,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref article "1" quotation⟩

private def registry? : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun key r =>
    (variants.find? fun e => editionFamily.reference? e == some r).bind (pin key))
    pin [fixture]).toOption

private def obligation (edition : Edition) (values : Facts) : Option (NKind × FactStatus) := do
  let db ← registry?
  let source ← (db.atEdition obligationKey edition).toOption
  let mode ← (query source `typedEffect.mode).toOption
  let rule ← (query source `typedEffect.rule).toOption
  let (plan,bindings) ← rule.conditionInputs.toOption
  guard (bindings.length == if edition == .enactedinitial then 1 else 2)
  let kind ← mode.cursor.modality
  return (kind,plan.evaluate values)

#guard variants.all fun e => obligation e (fun _ => .established) == some (.duty,.established)
#guard obligation .amendedlater (fun name =>
  if name.getString! == "second" then .negated else .established) == some (.duty,.negated)

-- A genuinely independent interpretation remains an ordinary typed function.
-- Source selection does not convert it into a legal norm; the source condition
-- is still discoverable, independently of this interpretation.
private def report (status : FactStatus) : FactStatus := status

#guard variants.all fun edition => (show Option Bool from do
  let db ← registry?
  let source ← (db.atEdition reportKey edition).toOption
  let actual ← (query source `plainFunction.report).toOption
  let (plan,bindings) ← actual.conditionInputs.toOption
  guard (bindings.length == 1 && plan.inputs == bindings.map (·.name))
  return actual.cursor.modality.isNone &&
    [FactStatus.established,.negated,.undetermined].all (fun status =>
      report status == status && plan.evaluate (fun _ => status) == status)).getD false

end NativeTypedConditionEffect
