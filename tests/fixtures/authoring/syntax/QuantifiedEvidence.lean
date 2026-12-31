import tests.fixtures.authoring.support.StaticSourceFixture
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Quantity

namespace QuantifierLogicFixture
open CnLaw.LegalModel CnLaw.Organization
-- Two witnesses can be different: ∀x ∃y, x=y; ∃y ∀x, x=y is false.
private def domain (_ : Nat) : FactStatus := .established
#guard ScopeQuantifier.universal.observe [1,2] true domain (fun x =>
  ScopeQuantifier.existential.observe [1,2] true domain (fun y => FactStatus.ofBool (x == y))) == .established
#guard ScopeQuantifier.existential.observe [1,2] true domain (fun y =>
  ScopeQuantifier.universal.observe [1,2] true domain (fun x => FactStatus.ofBool (x == y))) == .negated
#guard ScopeQuantifier.universal.observe ([] : List Nat) false domain domain == .undetermined
#guard ScopeQuantifier.existential.observe ([] : List Nat) false domain domain == .undetermined
#guard ScopeQuantifier.existential.observe [1] false domain domain == .established
#guard ScopeQuantifier.universal.observe [1] false domain (fun _ => .negated) == .negated
#guard ScopeQuantifier.existential.observe [1] true (fun _ => .undetermined) domain == .undetermined
#guard ScopeQuantifier.universal.observe [1] true (fun _ => .undetermined) (fun _ => .negated) == .undetermined
end QuantifierLogicFixture

namespace QuantifiedArgumentFixture
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel
open AuthoringFixtureSupport (singleArchive edited atPath)
edition_family for registered "quantified-argument" titled "Quantified native roles" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S relation source 1 "1"
    | NOUN .nsubj
      | DET "every" .det => model each : ScopeQuantifier := .universal => { explanation := "For each group." }
      | NOUN "group" => model group : ObjectId := ⟨"fixture.group"⟩ => { explanation := "Domain." }
    | ADV "all" .advmod, { explanation := "Agreement with the determiner, no independent domain.", value := .term relation.each }
    | AUX "must" .aux => model duty : NKind := .duty => { explanation := "Duty." }
    | VERB "have" => model possess : ObjectId := ⟨"fixture.have"⟩ => { explanation := "Relation." }
    | NOUN .obj
      | DET "some" .det => model witness : ScopeQuantifier := .existential => { explanation := "A witness within this subject's scope." }
      | NOUN "representative" => model representative : ObjectId := ⟨"fixture.representative"⟩ => { explanation := "Dependent domain." }
private def key := fixture.key `relation
private def editions : List Edition := [.enactedinitial,.amendedlater]
private def corpus := singleArchive [fixture] editionFamily.reference? editions key
  "everygroupallmusthavesomerepresentative"
private def valid {db : Registry Edition} (s : Selected db key) : Bool := (show Option Bool from do
  let verb ← (query s `relation.possess).toOption
  let pred ← verb.cursor.predication.toOption
  let outer ← pred.subject.role .det
  let inner ← pred.object.role .det
  let a ← pred.subject.nominalHead.toOption
  let b ← pred.object.nominalHead.toOption
  let aId ← a.objectId.toOption
  let bId ← b.objectId.toOption
  return aId == ⟨"fixture.group"⟩ && bId == ⟨"fixture.representative"⟩ &&
    outer.binding.bind (·.meaning) == some (.quantifier .universal) &&
    inner.binding.bind (·.meaning) == some (.quantifier .existential) &&
    outer.node.row.names.contains `relation.each && inner.node.row.names.contains `relation.witness &&
    outer.id == (← (query s `relation.each).toOption).id &&
    inner.id == (← (query s `relation.witness).toOption).id &&
    outer.id == (← atPath s [0,0]).id && inner.id == (← atPath s [4,0]).id).getD false
private def check (e : Edition) (bad : Bool) : Bool := (show Option Bool from do
  let db ← corpus
  let s ← (db.atEdition key e).toOption
  guard (valid s)
  if !bad then return true
  let changedDb ← edited s fun row => if row.names.contains `relation.each then
      {row with grammar := {row.grammar with dependency := some .amod}} else row
  let changed ← (changedDb.atEdition key e).toOption
  return changed.record.tree.index.text == s.record.tree.index.text && !valid changed).getD false
#guard check .enactedinitial false
#guard editions.all (fun e => check e false)
#guard check .enactedinitial true
end QuantifiedArgumentFixture

namespace NumericalQuantifierFixture
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
open AuthoringFixtureSupport (singleArchive edited atPath)
open CnLaw.Quantitative (QuantityCriterion QuantitySample)
edition_family for registered "numerical-quantifier" titled "Exact count in quantified domain" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S allocation source 1 "1"
    | NOUN .nsubj
      | DET "every" .det => model each : ScopeQuantifier := .universal => { explanation := "For each group." }
      | NOUN "group" => model group : ObjectId := ⟨"fixture.group"⟩ => { explanation := "Domain." }
    | AUX "must" .aux => model obligation : NKind := .duty => { explanation := "Duty." }
    | VERB "have" => model possess : ObjectId := ⟨"fixture.have"⟩ => { explanation := "Relation." }
    | NOUN .obj
      | NUM "two" .nummod => model amount : QuantityCriterion :=
          (.exact ⟨.eq,2,.count,⟨"representation","per group"⟩⟩) => { explanation := "Exact count." }
      | NOUN "representatives" => model representative : ObjectId := ⟨"fixture.representative"⟩ => { explanation := "Measured object." }
private def key := fixture.key `allocation
private def editions : List Edition := [.enactedinitial,.amendedlater]
private def corpus := singleArchive [fixture] editionFamily.reference? editions key
  "everygroupmusthavetworepresentatives"
private def actual {db : Registry Edition} (s : Selected db key) :
    Option (ScopeQuantifier × QuantityCriterion) := do
  let verb ← (query s `allocation.possess).toOption
  let pred ← verb.cursor.predication.toOption
  let det ← pred.subject.role .det
  let some (.quantifier q) := det.binding.bind (·.meaning) | none
  let amount ← pred.object.role .nummod
  let owner ← pred.object.nominalHead.toOption
  let ownerId ← owner.objectId.toOption
  let some (.quantity criterion) := amount.binding.bind (·.meaning) | none
  guard (ownerId == ⟨"fixture.representative"⟩ &&
    amount.node.row.names.contains `allocation.amount && owner.node.row.names.contains `allocation.representative &&
    amount.id == (← (query s `allocation.amount).toOption).id &&
    owner.id == (← (query s `allocation.representative).toOption).id &&
    amount.id == (← atPath s [3,0]).id && owner.id == (← atPath s [3,1]).id &&
    q == .universal && criterion == .exact ⟨.eq,2,.count,⟨"representation","per group"⟩⟩)
  return (q,criterion)

private def check (e : Edition) (bad : Bool) : Bool := (show Option Bool from do
  let db ← corpus
  let s ← (db.atEdition key e).toOption
  let (q,criterion) ← actual s
  if bad then
    let changedDb ← edited s fun row => if row.names.contains `allocation.amount then
      {row with grammar := {row.grammar with dependency := some .advmod}} else row
    let changed ← (changedDb.atEdition key e).toOption
    return changed.record.tree.index.text == s.record.tree.index.text && (actual changed).isNone
  let evidence := fun (amount : Nat) (complete : Bool) =>
    q.observe ["a","b"] complete (fun _ => .established) fun member =>
      criterion.assessFor member ⟨amount,.count,criterion.basis,member⟩ none
  return evidence 2 true == .established && evidence 1 true == .negated &&
    evidence 2 false == .undetermined).getD false
#guard check .enactedinitial false
#guard editions.all (fun e => check e false)
#guard check .enactedinitial true
end NumericalQuantifierFixture
