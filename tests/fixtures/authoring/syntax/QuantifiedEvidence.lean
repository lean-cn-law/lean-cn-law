import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Query.Quantifiers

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
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "quantified-argument" titled "Quantified native roles" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S relation source 1 "1" model frame
    | NOUN .nsubj
      | DET "every" .det => model each : ScopeQuantifier := .universal => { explanation := "For each group." }
      | NOUN "group" => model group : ObjectId := ⟨"fixture.group"⟩ => { explanation := "Domain." }
    | ADV "all" .advmod, { explanation := "Agreement with the determiner, no independent domain.", value := .term relation.each }
    | AUX "must" .aux => model duty : NKind := .duty => { explanation := "Duty." }
    | VERB "have" => model possess : ObjectId := ⟨"fixture.have"⟩ => { explanation := "Relation." }
    | NOUN .obj
      | DET "some" .det => model witness : ScopeQuantifier := .existential => { explanation := "A witness within this subject's scope." }
      | NOUN "representative" => model representative : ObjectId := ⟨"fixture.representative"⟩ => { explanation := "Dependent domain." }
private def valid (f : SourcePredicateFrame) : Bool :=
  match f.quantifiedArguments? with
  | some [outer, inner] =>
    outer.role == .nsubj && outer.domain.value == some relation.group &&
    outer.quantifier.value == .universal && outer.quantifier.source == ⟨[0,0]⟩ &&
    inner.role == .obj && inner.domain.value == some relation.representative &&
    inner.quantifier.value == .existential && inner.quantifier.source == ⟨[4,0]⟩
  | _ => false
#guard valid relation.frame
#guard [Edition.enactedinitial, .amendedlater].all fun e =>
  (relation.frame.queryAt e).any fun q =>
    (q.evaluate SourceNodeCase.selected).toOption.any fun r => valid r.model.expected
#guard
  let tree := relation.syntax
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``relation.each then node.withDependency .amod else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    !(changed.predicateFrameFor? ``relation.frame).any valid
end QuantifiedArgumentFixture

namespace NumericalQuantifierFixture
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
open CnLaw.Semantics.ComparisonConditions (QuantityCriterion QuantitySample)
edition_family for registered "numerical-quantifier" titled "Exact count in quantified domain" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S allocation source 1 "1" model frame
    | NOUN .nsubj
      | DET "every" .det => model each : ScopeQuantifier := .universal => { explanation := "For each group." }
      | NOUN "group" => model group : ObjectId := ⟨"fixture.group"⟩ => { explanation := "Domain." }
    | AUX "must" .aux => model obligation : NKind := .duty => { explanation := "Duty." }
    | VERB "have" => model possess : ObjectId := ⟨"fixture.have"⟩ => { explanation := "Relation." }
    | NOUN .obj
      | NUM "two" .nummod => model amount : QuantityCriterion :=
          (.exact ⟨.eq,2,.count,⟨"representation","per group"⟩⟩) => { explanation := "Exact count." }
      | NOUN "representatives" => model representative : ObjectId := ⟨"fixture.representative"⟩ => { explanation := "Measured object." }
private def valid (f : SourcePredicateFrame) : Bool :=
  match f.quantityBindings? with
  | some [q] => q.role == .obj && q.owner.value == some allocation.representative &&
      q.criterion.value == allocation.amount && q.criterion.dependency == some .nummod &&
      q.criterion.source == ⟨[3,0]⟩ && q.owner.source == ⟨[3,1]⟩
  | _ => false
#guard valid allocation.frame
private def evidence (amount : Nat) (complete : Bool) : QuantifiedQuantityCase :=
  { candidates := ["a","b"], complete := complete,
    membership := fun _ _ => .established,
    observe := fun q member => if q.owner.value == some allocation.representative then
       some ⟨⟨amount,.count,q.criterion.value.basis,member⟩,none⟩ else none }
#guard [Edition.enactedinitial, .amendedlater].all fun e =>
  (allocation.frame.queryAt e).any fun q =>
    (q.evaluate SourceNodeCase.selected).toOption.any (fun r => valid r.model.expected) &&
    q.evaluate (evidence 2 true) == .ok .established &&
    q.evaluate (evidence 1 true) == .ok .negated &&
    q.evaluate (evidence 2 false) == .ok .undetermined
#guard
  let tree := allocation.syntax
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``allocation.amount then node.withDependency .advmod else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    !(changed.predicateFrameFor? ``allocation.frame).any valid
end NumericalQuantifierFixture
