import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Normative.Norm
import CnLaw.Kernel.Normative.RulePair
import CnLaw.Kernel.Syntax.Tree.Projection
import CnLaw.Kernel.Syntax.Query.Conditions
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Entity.Objects
import CnLaw.Kernel.Quantitative.NumericBounds
import CnLaw.Kernel.Quantitative.ThresholdChange

/-! AI: A synthetic source and a complete author tree, not a statement of law. -/
namespace CnLaw.AuthorMinimalArticle
open CnLaw.Syntax CnLaw.Objects

-- Parse, without elaborating, to detect revival of either retired spelling.
run_cmd do
  let env ← Lean.getEnv
  for (before, after) in [("| VERB \"x\"", " => {}"),
      ("| ADP .adjunction", "\n  | ADP \"x\"")] do
    let parse := fun text => Lean.Parser.runParserCategory env `articleIndentedLine text
    unless (parse (before ++ after)).isOk do throwError "invalid control"
    if (parse (before ++ " condition_input" ++ after)).isOk then
      throwError "retired condition syntax accepted"

-- The former collection keyword is retired from the author grammar.
run_cmd do
  let env ← Lean.getEnv
  let parse := Lean.Parser.runParserCategory env `articlePhraseExport
  unless (parse "as members").isOk do throwError "node naming syntax unavailable"
  for retired in ["collect members", "collect_selected members", "model_word members",
      "model_phrase members", "root_field members", "condition_input members"] do
    if (parse retired).isOk then throwError "retired article syntax accepted"

-- Leaf values and references share the model and naming entrypoints.
run_cmd do
  let env ← Lean.getEnv
  let parse := Lean.Parser.runParserCategory env `articleIndentedLine
  unless (parse "| NOUN \"x\" as named").isOk do throwError "leaf naming syntax unavailable"
  for retired in ["| NOUN \"x\" (name := 1)", "| NOUN \"x\" (name)"] do
    if (parse retired).isOk then throwError "retired leaf binding syntax accepted"

-- Native conjunction replaces the retired binary punctuation-pair interfaces.
run_cmd do
  let env ← Lean.getEnv
  let parse := fun text => Lean.Parser.runParserCategory env `articleIndentedLine text
  for (current, retired) in [
      ("| VERB\n  | VERB\n    | VERB \"x\"",
       "| VERB\n  | VERB [coordination]\n    | VERB \"x\""),
      ("| VERB\n  | PUNCT \"、\" [left] at_slot coord , {}",
       "| VERB\n  | PUNCT \"、\" [left, right] at_slot coord , {}")] do
    unless (parse current).isOk do throwError "invalid coordination control"
    if (parse retired).isOk then throwError "retired punctuation-pair syntax accepted"

-- The independent term-level duplicate tree syntax is retired.
run_cmd do
  let env ← Lean.getEnv
  if (Lean.Parser.runParserCategory env `term "(| S\n  | NOUN \"x\")").isOk then
    throwError "retired standalone article-tree term accepted"

edition_family for registered "fixture-author-minimal" titled "最小作者示例" where
  enacted ("2020-01-01", 20200101)

-- Local evidence groups need neither a subordinate clause nor a second operation.
/-- error: expected a predicate head or conjunct in the condition -/
#guard_msgs in
formalized_article rejectedStandalone1 retained_from .enacted2020 where
  | S rejected source 901 "1"
    | NOUN .any
      | NOUN "a" => model first : ObjectId := ⟨"a"⟩ => {}
      | NOUN "b" .obj => model second : ObjectId := ⟨"b"⟩ => {}
/-- error: expected separate condition operands -/
#guard_msgs in
formalized_article rejectedStandalone2 retained_from .enacted2020 where
  | S rejected source 902 "1"
    | VERB condition
      | ADV "x" .advmod
      | VERB "y" => model action : ObjectId := ⟨"y"⟩ => {}
/-- error: duplicate condition reading -/
#guard_msgs in
formalized_article rejectedStandalone3 retained_from .enacted2020 where
  | S rejected source 903 "1"
    | VERB .any model combine := ConditionGrouping.all
      | ADV "x" .advmod => model qualifier : ObjectId := ⟨"x"⟩ => {}
      | VERB "y" => model action : ObjectId := ⟨"y"⟩ => {}

-- The authoring prefix must not reserve an ordinary Lean name.
example (model : Nat → Nat) : model (1 + 0) = model 1 := rfl


-- A simple predication exposes its arguments in source order. The caller
-- may supply a different record, so validate its values, not the constants.
formalized_article argumentExample retained_from .enacted2020 where
  | S predication source 1 "1"
    | NOUN
      | NOUN "A" =>
          model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "V" =>
          model action : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Action." }
      | NOUN "B" =>
          model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }
      , { formalization := fun node =>
            model modality : CnLaw.NKind := .purpose => node }

example : predication.model.expected =
    (⟨predication.agent, predication.action, predication.target⟩ : predication.model.Shape) := rfl
private def matchesAgent (m : predication.model.Shape) := m.agent == predication.agent
#guard matchesAgent predication.model.expected
#guard !matchesAgent { predication.model.expected with agent := predication.target }

/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
formalized_article competingExample retained_from .enacted2020 where
  | S competingPredication source 1 "1"
    | NOUN
      | NOUN "A" =>
          model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "V" =>
          model action : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Action." }
      | NOUN "B" =>
          model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }
      , { formalization := fun node =>
            model modality : CnLaw.NKind := .purpose =>
            model alternative : CnLaw.NKind := .duty => node }

formalized_article exampleArticle retained_from .enacted2020 where
  -- AI 层级原文：句子｜机关登记事项。
  | S registration source 1 "1"
    | NOUN "机关"
    | VERB "登记"
    | NOUN "事项" =>
        (model subject := (⟨"example.item"⟩ : ObjectId) =>
          { explanation := "登记所指事项，不断言该行为已经发生。" })
    | PUNCT "。"

#guard registration.model.quotation == "机关登记事项。"
#guard exampleArticle.reviewProjection.get.sentences.length == 1

/-! Relative selections distinguish a direct relation from a non-nearest
ancestor. Intervening nodes need not themselves declare a model. -/
formalized_article ancestorExample retained_from .enacted2020 where
  | S nesting source 2 "1"
    | NOUN "甲" =>
        model subject : (Type → ObjectId) :=
          fun _ => ⟨"example.outer"⟩ =>
          { explanation := "外层模型。", value := .termAtType subject }
    | NOUN "乙" =>
        model innerValue : ObjectId := ⟨"example.inner"⟩ =>
          { explanation := "内层模型。" }
    | VERB .adjunction (outerRef := NodeProjection.field nesting.subjectBinding
        `outer .modifier (fun shape => shape.subject))
      | NOUN .adjunction (innerRef := NodeProjection.field nesting.subjectBinding
          `inner .modifier (fun shape => shape.innerValue))
        | PART "的" []
        | PART "之" [-1]
        | VERB .adjunction
          | PART "在" [-2]
          | NOUN .adjunction
            | PART "所" [-3]
    | PUNCT "。"

example (T : Type) : (nesting.model T).expected.subject = nesting.subject T := rfl
example (T : Type) : (nesting.model T).expected.innerValue = nesting.innerValue := rfl
-- Both selectors produce ObjectId. Swapping the two selectors must be observable.
#guard nesting.outerRef.project Nat == (⟨"example.outer"⟩ : ObjectId)
#guard nesting.innerRef.project Nat == (⟨"example.inner"⟩ : ObjectId)
#guard (nesting.model Nat).reading.source.quotation == "甲乙的之在所。"

example : ((nesting.components.filter fun word =>
    ["的", "之", "在", "所"].contains word.text).map (·.value)) =
    [nesting.innerRef.review, nesting.outerRef.review, nesting.outerRef.review,
      nesting.outerRef.review] := rfl

/-! A default review exposes the full typed payload. An explicit projection
must survive even when the two words have the same underlying value. -/
formalized_article projectionExample retained_from .enacted2020 where
  -- AI 层级原文：句子｜甲乙。
  | S showFields source 3 "1"
    | NOUN "甲" =>
        model pair : (ObjectId × ObjectId) :=
          (⟨"fixture.left"⟩, ⟨"fixture.right"⟩) =>
            { explanation := "两端。" }
    | NOUN "乙" =>
        model selected := showFields.pair =>
          { explanation := "仅第二端。", value := .term selected.2 }
    | PUNCT "。"

example : ((showFields.components.filter fun word =>
    ["甲", "乙"].contains word.text).map (·.value)) =
    [.term showFields.pair, .term (⟨"fixture.right"⟩ : ObjectId)] := rfl

-- The alias consumes the only other value. Only the final result is public.
formalized_article exposedExample retained_from .enacted2020 where
  | S ownField source 11 "1"
    | NOUN
      | NOUN "owner" =>
          model localOwner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
      | NOUN "alias" =>
          model ownerAlias := ownField.localOwner => { explanation := "Same owner." }
    | PUNCT "."

example : ownField.model.expected.ownerAlias = ownField.localOwner := rfl
example : ownField.model.Shape := ⟨ownField.ownerAlias⟩

/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
formalized_article ambiguousResults retained_from .enacted2020 where
  | S twoResults source 12 "1"
    | NOUN "owner" =>
        model firstOwner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
    | NOUN "alias" =>
        model otherOwner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Independent." }
    | PUNCT "."

-- A lexical detail can stay on the tree when a direct predicate has a
-- single typed evaluator. An additional query must really consume it.
formalized_article predicateResultExample retained_from .enacted2020 where
  | S applied source 142 "1"
    | VERB
      | NOUN "X" => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Agent." }
      | VERB "acts" => model operation : ObjectId := ⟨"fixture.op"⟩ => { explanation := "Act." }
      | NOUN "X" => model other : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Other." }
      , { formalization := fun node =>
          model matchesPair : (ObjectId → ObjectId → Bool) :=
            (fun a b => a == applied.actor && b == applied.operation) =>
          model reversed : (ObjectId → ObjectId → Bool) :=
            (fun a b => matchesPair b a) => node }

example : applied.model.expected = (⟨applied.matchesPair⟩ : applied.model.Shape) := rfl
#guard applied.model.expected.matchesPair ⟨"fixture.actor"⟩ ⟨"fixture.op"⟩
#guard !applied.model.expected.matchesPair applied.other applied.operation
#guard applied.reversed applied.operation applied.actor

-- The same query through a local binding must publish the same field.
private abbrev PredicateType := ObjectId → ObjectId → Bool
formalized_article letPredicateExample retained_from .enacted2020 where
  | S throughLet source 142 "1"
    | VERB
      | NOUN "X" => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Agent." }
      | VERB "acts" => model operation : ObjectId := ⟨"fixture.op"⟩ => { explanation := "Act." }
      | NOUN "X" => model other : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Other." }
      , { formalization := fun node =>
          model matchesPair : PredicateType :=
            (let predicate := fun (a b : ObjectId) => a == throughLet.actor && b == throughLet.operation
             predicate) =>
          model reversed : PredicateType :=
            (fun a b => matchesPair b a) => node }

example : throughLet.model.expected = (⟨throughLet.matchesPair⟩ : throughLet.model.Shape) := rfl
#guard throughLet.model.expected.matchesPair ⟨"fixture.actor"⟩ ⟨"fixture.op"⟩
#guard !throughLet.model.expected.matchesPair throughLet.other throughLet.operation
#guard throughLet.reversed throughLet.operation throughLet.actor

/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
formalized_article competingPredicates retained_from .enacted2020 where
  | S ambiguousPair source 142 "1"
    | VERB
      | NOUN "X" => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Agent." }
      | VERB "acts" => model operation : ObjectId := ⟨"fixture.op"⟩ => { explanation := "Act." }
      | NOUN "X" => model other : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Other." }
      , { formalization := fun node =>
          model matchesPair : (ObjectId → ObjectId → Bool) :=
            (fun a b => a == ambiguousPair.actor && b == ambiguousPair.operation) =>
          model reversed : (ObjectId → ObjectId → Bool) :=
            (fun a b => b == ambiguousPair.actor && a == ambiguousPair.operation) => node }

/-- error: inferred sentence result is not read by its query -/
#guard_msgs in
formalized_article shadowEvaluatorExample retained_from .enacted2020 where
  | S shadowedCall source 142 "1"
    | VERB
      | NOUN "X" => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Agent." }
      | VERB "acts" => model operation : ObjectId := ⟨"fixture.op"⟩ => { explanation := "Act." }
      | NOUN "X" => model other : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Other." }
      , { formalization := fun node =>
          model matchesPair : (ObjectId → ObjectId → Bool) :=
            (fun a b => a == shadowedCall.actor && b == shadowedCall.operation) =>
          model reversed : (ObjectId → ObjectId → Bool) :=
            (fun a b => let matchesPair := fun (x y : ObjectId) => x == y; matchesPair b a) => node }

-- Same-typed inputs are distinguished by their node names. Only the
-- complete ordered result belongs to the sentence interface.
formalized_article phraseExample retained_from .enacted2020 where
  | S directed source 13 "1"
    | NOUN export_term routeTerm
      | NOUN "A" => model origin : ObjectId := ⟨"a"⟩ => { explanation := "Origin." }
      | NOUN "B" => model target : ObjectId := ⟨"b"⟩ => { explanation := "Target." }
      , { formalization := fun node =>
          model route := (directed.origin, directed.target) => node }
    | PUNCT "."

example : directed.model.Shape := ⟨directed.route⟩
example : directed.model.expected.route = (⟨"a"⟩, ⟨"b"⟩) := rfl

-- The direct phrase model wins over either child, even when the sentence
-- already scheduled its calculation as a root output.
formalized_article reusedRoute retained_from .enacted2020 where
  | S inheritedRoute source 131 "1"
    | NOUN "AB" => use_term directed.routeTerm as route => { explanation := "Same route." }

example : inheritedRoute.route = ((⟨"a"⟩ : ObjectId), (⟨"b"⟩ : ObjectId)) := rfl

-- A reference stays one leaf. Follow the declaration identity in the selected
-- edition to inspect its ordered constituents without exporting them again.
#guard let citing := inheritedRoute.syntax
  citing.components.map (·.text) == ["AB"] &&
  match inheritedRoute.termEntries.get with
  | [ref] =>
    !ref.declaresTerm && ref.term == directed.routeTerm &&
    match directed.termEntries.get.filter (fun entry =>
        entry.declaresTerm && entry.term == ref.term &&
        entry.source.provision.law == ref.source.provision.law &&
        entry.source.provision.edition == ref.source.provision.edition) with
    | [entry] =>
      entry.source.quotation == "AB." && entry.firstToken == 0 && entry.tokenCount == 2 &&
        match directed.syntax.subtrees.filter (fun node => node.value.cat.terms.any fun (term, declares, _) =>
            declares && term == ref.term) with
        | [phrase] =>
          (ClauseTree.components phrase).map (fun c => (c.text, c.explanation)) ==
            [("A", "Origin."), ("B", "Target.")]
        | _ => false
    | _ => false
  | _ => false

-- A typed phrase consumer makes its exact inputs addressable. The lexical
-- inputs and a private calculation do not become additional public fields.
formalized_article phrasePaths retained_from .enacted2020 where
  | S routeParts source 18 "1"
    | NOUN export_term startTerm
      | NOUN "a" => model fromKey : ObjectId := ⟨"a"⟩ => { explanation := "routeParts.hidden" }
      , { formalization := fun node =>
          model startIdentity := routeParts.fromKey =>
          model startKey := (routeParts.startIdentity, true) => node }
    | NOUN
      | NOUN "b" => model toKey : ObjectId := ⟨"b"⟩ => { explanation := "Endpoint." }
      , { formalization := fun node =>
          model endKey := (routeParts.toKey, true) =>
          model route := (routeParts.startKey, routeParts.endKey) =>
          model hidden := route.1 =>
          model afterRoute := routeParts.hidden => node }
    | PUNCT "."

run_cmd do
  let env ← Lean.getEnv
  if env.contains `CnLaw.AuthorMinimalArticle.routeParts.startTerm.exportedModel then
    throwError "multiple phrase models must not silently select a default"

example : routeParts.model.Shape :=
  ⟨routeParts.route⟩
example : routeParts.model.expected.route = ((⟨"a"⟩, true), (⟨"b"⟩, true)) := rfl
#guard routeParts.startKey != routeParts.endKey

-- Keep both words but connect both endpoints to the same intermediate.
/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
formalized_article wrongPaths retained_from .enacted2020 where
  | S wrongParts source 18 "1"
    | NOUN export_term wrongTerm
      | NOUN "a" => model fromKey : ObjectId := ⟨"a"⟩ => { explanation := "wrongParts.hidden" }
      , { formalization := fun node =>
          model startIdentity := wrongParts.fromKey =>
          model startKey := (wrongParts.startIdentity, true) => node }
    | NOUN
      | NOUN "b" => model toKey : ObjectId := ⟨"b"⟩ => { explanation := "Endpoint." }
      , { formalization := fun node =>
          model endKey := (wrongParts.toKey, true) =>
          model route := (wrongParts.startKey, wrongParts.startKey) =>
          model hidden := route.1 =>
          model afterRoute := wrongParts.hidden => node }
    | PUNCT "."

/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
formalized_article missingTarget retained_from .enacted2020 where
  | S incomplete source 14 "1"
    | NOUN
      | NOUN "A" => model origin : ObjectId := ⟨"a"⟩ => { explanation := "Origin." }
      | NOUN "B" => model target : ObjectId := ⟨"b"⟩ => { explanation := "Target." }
      , { formalization := fun node =>
          model route := (incomplete.origin, incomplete.origin) => node }
    | PUNCT "."

/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
formalized_article competingResults retained_from .enacted2020 where
  | S alternatives source 15 "1"
    | NOUN
      | NOUN "A" => model origin : ObjectId := ⟨"a"⟩ => { explanation := "Origin." }
      | NOUN "B" => model target : ObjectId := ⟨"b"⟩ => { explanation := "Target." }
      , { formalization := fun node =>
          model forward := (alternatives.origin, alternatives.target) =>
          model backward := (alternatives.target, alternatives.origin) => node }
    | PUNCT "."

/- Only the Type binder is supplied. The next argument and ordinary
functions in the same sentence must remain available to the caller. -/
formalized_article familyExample retained_from .enacted2020 where
  | S mixed source 4 "1"
    model functions : ((T : Type) → (T → T) × (Nat → Nat)) :=
      (fun T => (mixed.dependent T, mixed.ordinary))
    | NOUN "甲" =>
        model dependent : ((T : Type) → T → T) :=
          (fun _ x => x) =>
            { explanation := "保留实例参数。", value := .termAtType dependent }
    | NOUN "乙" =>
        model ordinary : (Nat → Nat) := Nat.succ =>
          { explanation := "普通函数。" }
    | PUNCT "。"

example : (mixed.model Bool).expected.functions.1 true = true := rfl
example : (mixed.model Nat).expected.functions.1 7 = 7 := rfl
example : (mixed.model Bool).expected.functions.2 7 = 8 := rfl

/- A coordinator inherits the direct collection, even with an unrelated
spelling. An explicit review outside that collection keeps its own value. -/
formalized_article collectionExample retained_from .enacted2020 where
  | S grouped source 5 "1"
    | NOUN as members
      | NOUN "A" =>
          model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj =>
          model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
    | CCONJ "or" , { explanation := "Explicit.", value := .term grouped.first }

example : ((grouped.components.filter fun word =>
    ["&", "or"].contains word.text).map (·.value)) =
    [.term grouped.members, .term grouped.first] := rfl

/- The collection stays visible. Only a result depending on every input
is inferred alongside it. Dropping the owner must not add a public field. -/
formalized_article collectedSummary retained_from .enacted2020 where
  | S combined source 16 "1"
    | NOUN "X" =>
        model owner : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Owner." }
    | NOUN as members
      | NOUN "A" =>
          model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj =>
          model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model summary := (combined.owner, combined.members) => node }

  | S combinedUse source 16 "2"
    | NOUN "Y" => model referent := combined.summary.1 => { explanation := "Selected owner." }

-- Keep source, occurrence and reading unchanged. Only the supplied phrase
-- value changes. Reading its original declaration would miss this change.
#guard
  let original := combined.model
  let changed := { original.expected with summary := (combined.second, [combined.first]) }
  let ref := combined.summaryRef
  let replacement := { original with expected := changed }
  let rebind := fun targets => ClauseTree.bindField combined.syntax none ref.field original targets
    ref.inherited.term ref.windowFor ref.admitsSource
  let question : Terminology.QueryContext (ObjectId × List ObjectId) Bool Nat ObjectId :=
    ⟨combinedUse.model.reading, fun _ _ _ => true, fun _ _ _ _ => true,
      fun value _ known => if known then some value.1 else none⟩
  let ask := fun targets day known =>
    (rebind targets).queryUseAt question CnLaw.TemporalValidity.dateClock day known
  ask [original] 20200101 true == some combined.owner &&
    ask [replacement] 20200101 true == some combined.second &&
    ask [original, replacement] 20200101 true == none &&
    ask [replacement] 20191231 true == none &&
    ask [replacement] 20200101 false == none &&
    ref.field.select original.expected == combined.summary &&
    ref.field.select changed == changed.summary &&
    ((rebind [replacement]).resolve? combinedUse.model.reading.source).any fun use =>
      use.value == changed.summary && use.value != combined.summary &&
        use.target == original.reading.source

example : combined.model.expected.summary =
    (combined.owner, [combined.first, combined.second]) := rfl
example : combined.model.expected.members = combined.members := rfl

formalized_article incompleteSummary retained_from .enacted2020 where
  | S partialResult source 17 "1"
    | NOUN "X" =>
        model owner : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Owner." }
    | NOUN as members
      | NOUN "A" =>
          model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj =>
          model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model summary := ((⟨"fixture.x"⟩ : ObjectId), partialResult.members) => node }

  | S localUse source 17 "2"
    | NOUN "Y" => model referent := partialResult.owner => { explanation := "Same object." }

  | S phraseUse source 17 "3"
    | NOUN "Y" => model referent := partialResult.summary.1 => { explanation := "Object from the phrase." }

-- Citation follows the target even though its payload stays private to the tree.
example : partialResult.model.Shape := ⟨partialResult.members⟩
example : localUse.referent = partialResult.owner := rfl
#guard (partialResult.ownerRef.resolve? localUse.model.reading.source).any fun use =>
  use.value == partialResult.owner && use.target == partialResult.model.reading.source
#guard (partialResult.ownerRef.resolve?
  { localUse.model.reading.source with provision.edition := "unregistered" }).isNone

private def useQuestion : Terminology.QueryContext ObjectId Bool Nat ObjectId :=
  ⟨localUse.model.reading, fun _ _ _ => true, fun _ _ _ _ => true,
    fun value _ known => if known then some value else none⟩

#guard
  let ask := fun day facts choice => partialResult.ownerRef.queryUseAt useQuestion CnLaw.TemporalValidity.dateClock day facts choice
  let replacement : Terminology.Candidate ObjectId :=
    ⟨partialResult.ownerRef.inherited.term, `another, fun _ => ⟨"fixture.y"⟩⟩
  ask 20200101 true none == some partialResult.owner &&
    ask 20200101 true (some ⟨replacement, by
      refine ⟨20200101, true, rfl, by decide, by decide, ?_⟩
      change (⟨"fixture.x"⟩ : ObjectId) ≠ ⟨"fixture.y"⟩
      decide⟩) == some ⟨"fixture.y"⟩ &&
    ask 20200101 false none == none &&
    ask 20191231 true none == none

-- The phrase spans A, & and B. Its model remains absent from Shape.
example : phraseUse.referent = partialResult.summary.1 := rfl
#guard partialResult.summaryRef.firstToken == some 1 &&
  partialResult.summaryRef.tokenCount == 3 && partialResult.summaryRef.span == some (1, 4) &&
  partialResult.ownerRef.tokenCount == 1
#guard (partialResult.summaryRef.resolve?
  { phraseUse.model.reading.source with provision.edition := "unregistered" }).isNone
#guard
  let question : Terminology.QueryContext (ObjectId × List ObjectId) Bool Nat ObjectId :=
    ⟨phraseUse.model.reading, fun _ _ _ => true, fun _ _ _ _ => true,
      fun value _ known => if known then some value.1 else none⟩
  let ask := fun day facts choice => partialResult.summaryRef.queryUseAt question CnLaw.TemporalValidity.dateClock day facts choice
  let replacement : Terminology.Candidate (ObjectId × List ObjectId) :=
    ⟨partialResult.summaryRef.inherited.term, `alternative, fun _ => (⟨"fixture.y"⟩, [])⟩
  ask 20200101 true none == some phraseUse.referent &&
    ask 20200101 true (some ⟨replacement, by
      refine ⟨20200101, true, rfl, by decide, by decide, ?_⟩
      change (⟨"fixture.x"⟩ : ObjectId) ≠ ⟨"fixture.y"⟩
      decide⟩) == some ⟨"fixture.y"⟩ &&
    ask 20200101 false none == none &&
    ask 20191231 true none == none

-- Preserve every token. Moving the field onto a terminal or duplicating
-- its occurrence must invalidate the citation even with the same value.
private def checkPhraseLocation (duplicate : Bool) : Bool :=
  let original := partialResult.summaryRef
  let altered := RoseTree.map (fun label => match label with
    | .terminal c w => if w.text == "A" then
        .terminal { c with fields := original.field.name :: c.fields } w else label
    | .phrase c k => if duplicate then label else
        .phrase { c with fields := c.fields.erase original.field.name } k
    | _ => label) partialResult.syntax
  let moved := ClauseTree.bindField altered none original.field partialResult.model original.targets
  ClauseTree.grammar altered == ClauseTree.grammar partialResult.syntax &&
    (moved.resolve? phraseUse.model.reading.source).isNone
#guard checkPhraseLocation false && checkPhraseLocation true

formalized_article recordExample
  retained_from .enacted2020
  source 51
  where
  | S recordItem source "1"
    | NOUN "Item" => model subject : ObjectId := ⟨"example.item"⟩ => { explanation := "Object." }

-- Reading a sentence result uses the whole sentence as its target. A
-- comparison is local to the selected source and cannot fill missing facts.
#guard
  let bad := { recordItem.retainedSource with
    selectionAt := fun e => (recordItem.retainedSource.selectionAt e).map fun (tree, reading) =>
      (tree, { reading with source.provision.edition := "foreign" }) }
  (RetainedSource.declaredModelAt? (CnLaw.Edition.QueryScope.from articlePreparedWindows [.enacted2020]) bad .enacted2020).isNone

private def boundRegistration :=
  (recordItem.retainedBinding .enacted2020).get (by decide +kernel)

private def registrationQuestion :
    Terminology.QueryContext recordItem.model.Shape Bool Nat ObjectId :=
  ⟨boundRegistration.model.reading, fun _ _ _ => true, fun _ _ _ _ => true,
    fun value _ known => if known then some value.subject else none⟩

#guard
  let ask := fun day known choice =>
    boundRegistration.queryUseAt registrationQuestion recordExample.sourceWindow
      CnLaw.TemporalValidity.dateClock day known choice
  let other : Terminology.Candidate recordItem.model.Shape :=
    ⟨boundRegistration.inherited.term, `other, fun _ => ⟨⟨"fixture.y"⟩⟩⟩
  ask 20200101 true none == Terminology.readAt Edition.enacted2020 recordItem.modelAt (some ·.subject) &&
    ask 20200101 true none == some recordItem.subject &&
    ask 20200101 true (some ⟨other, by
      refine ⟨20200101, true, rfl, by decide +kernel, by decide +kernel, ?_⟩
      change (⟨"example.item"⟩ : ObjectId) ≠ ⟨"fixture.y"⟩
      decide⟩) == some ⟨"fixture.y"⟩ &&
    ask 20200101 false none == none && ask 20191231 true none == none &&
    (boundRegistration.queryUseAt { registrationQuestion with reading := localUse.model.reading }
      recordExample.sourceWindow CnLaw.TemporalValidity.dateClock 20200101 true).isNone

-- Only the data pair is a sentence field. The operation remains callable
-- at its node, even when it has the same types on both sides.
formalized_article comparedValues retained_from .enacted2020 where
  | S orderedPair source 52 "1"
    | NOUN "A" => model origin : Nat := 3 => { explanation := "Input." }
    | VERB
      | ADJ "before" => model relation : (Nat → Nat → Bool) := (· < ·) => { explanation := "Input." }
      | NOUN "B" => model destination : Nat := 5 => { explanation := "Input." }
      , { formalization := fun node =>
          model operands := (orderedPair.origin, orderedPair.destination) =>
          model checkPair :=
            (fun (_ : Unit) => match orderedPair.operands with
              | (x, y) => orderedPair.relation x y) => node }

example : orderedPair.model.Shape := ⟨(3, 5)⟩
example : orderedPair.model.expected.operands = (3, 5) := rfl
#guard orderedPair.checkPair () && !orderedPair.relation 5 3

-- A typed operation takes its immediate operands in tree order.
formalized_article differenceRule retained_from .enacted2020 where
  | S difference source 55 "1"
    | NOUN model remainder := Nat.sub
      | NUM "X" => model total : Nat := 7 => { explanation := "Whole." }
      | NUM "Y" => model removed : Nat := 2 => { explanation := "Part." }

example : difference.model.expected.remainder = 5 := rfl

-- All legal bounds use one comparator. The voting and single-cut APIs
-- accept only comparisons for which their arithmetic theorems apply.
example (x n : Nat) : NumericComparison.eq.test x n = (x == n) := rfl
example (x n : Nat) : ThresholdChange.holds .lt n x = decide (x < n) := rfl
example (x n : Nat) : ThresholdChange.holds .le n x = decide (x ≤ n) := rfl
example (x n : Nat) : ThresholdChange.holds .ge n x = decide (x ≥ n) := rfl
example (x n : Nat) : ThresholdChange.holds .gt n x = decide (x > n) := rfl
example (x n : Nat) (unit basis) :
    (Semantics.ComparisonConditions.Bound.mk .eq n unit basis).holds x = (x == n) := rfl
example : True := by
  fail_if_success have : VotingThreshold.ThresholdKind := .lt
  fail_if_success have : ThresholdChange.Op := .eq
  trivial

-- Surface words are irrelevant. A pair of numbers alone has no canonical
-- operator, and the comparator must belong to this phrase.
open CnLaw.VotingThreshold in
formalized_article fractionRule retained_from .enacted2020 where
  | S fraction source 58 "1"
    | NOUN model limit
      | NUM "X" => model ratio : (Nat × Nat) := (3, 7) => { explanation := "Share." }
      | ADV "Y" => model boundary : ThresholdKind := .strictlyMore => { explanation := "Strict." }

#guard !fraction.limit.meets 3 7 && fraction.limit.meets 4 7
example : True := by
  fail_if_success have := PhraseComposition.apply (7 : Nat) (2 : Nat)
  trivial

-- Identical subjects, independent local conditions. A single predicate has
-- one applicability test. Parallel predicates must not absorb each other.
formalized_article governedConditions retained_from .enacted2020 where
  | S singleDuty source 58 "1"
    | NOUN .nsubj condition
      | NOUN "A" => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Agent." }
    | VERB model first := CnLaw.NKind.duty
      | VERB "X" => model act : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Action." }
      | NOUN condition
        | NOUN "B" => model eligible : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Recipient." }
  | S equivalentDuty source 58 "3"
    | NOUN .nsubj condition
      | NOUN "A" => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Agent." }
    | VERB model first := (let result := CnLaw.NKind.duty; result)
      | VERB "X" => model act : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Action." }
      | NOUN condition
        | NOUN "B" => model eligible : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Recipient." }
  | S separateDuties source 58 "2"
    | NOUN .nsubj condition
      | NOUN "A" => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Agent." }
    | VERB model first := CnLaw.NKind.duty
      | VERB "X" => model act : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Action." }
      | NOUN condition
        | NOUN "B" => model eligible : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Recipient." }
    | VERB .conj model second := CnLaw.NKind.prohibition
      | VERB "Y" => model other : ObjectId := ⟨"fixture.y"⟩ => { explanation := "Other action." }
      | NOUN condition
        | NOUN "C" => model target : ObjectId := ⟨"fixture.c"⟩ => { explanation := "Other recipient." }

-- Source review may name its consumer. Evaluating that consumer here would
-- create a cycle as soon as its rule asks for the same source tree.
run_cmd do
  for (tree, result) in [(``singleDuty.syntax, ``singleDuty.model),
      (``equivalentDuty.syntax, ``equivalentDuty.model),
      (``separateDuties.syntax, ``separateDuties.model)] do
    let some body := (← Lean.getConstInfo tree).value? | throwError "missing source tree"
    if body.getUsedConstants.contains result then
      throwError "source tree {tree} depends on the completed model {result}"

example : singleDuty.syntax.value.cat.note.map (·.description) =
    some singleDuty.model.reading.conclusion := rfl
example : singleDuty.syntax.value.cat.note.bind (·.model) = some ``singleDuty.model := rfl
example : singleDuty.syntax.value.cat.note.map (·.scope) =
    some [("适用范围", singleDuty.model.reading.scopeNote)] := rfl

open CnLaw.Organization in
#guard (singleDuty.syntax.compileTuple `agent [`eligible]).toOption.any fun plan =>
  let states := [FactStatus.established, .negated, .undetermined]
  states.all fun a => states.all fun b =>
    let actor := fun k => if k == singleDuty.agent then a else .undetermined
    let actual := singleDuty.first.activeStatus (.established, actor, b)
    let other := equivalentDuty.first.activeStatus (.established, actor, b)
    (equivalentDuty.syntax.compileTuple `agent [`eligible]).toOption.any fun second =>
      second.inputs == plan.inputs && other == second.evaluate (a, b) &&
      actual == other && actual == plan.evaluate (a, b) && actual == a.and b
#guard separateDuties.syntax.value.cat.conditionGrouping.isNone &&
  (separateDuties.syntax.compileTuple `agent [`eligible, `target]).toOption.isNone &&
  separateDuties.first.activeStatus (.established, (fun _ => .established), .established) == .established &&
  separateDuties.second.activeStatus (.established, (fun _ => .established), .negated) == .negated

-- A subordinate clause cannot take over a sibling's subject condition.
/-- error: expected a direct predicate or conjunct -/
#guard_msgs in
formalized_article unrelatedClause retained_from .enacted2020 where
  | S misplacedClause source 58 "1"
    | NOUN .nsubj condition
      | NOUN "A" => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Agent." }
    | VERB model first := CnLaw.NKind.duty
      | VERB "X" => model act : ObjectId := ⟨"fixture.x"⟩ => { explanation := "First." }
    | VERB .advcl model second := CnLaw.NKind.duty
      | VERB "Y" => model other : ObjectId := ⟨"fixture.y"⟩ => { explanation := "Subordinate." }

/-- error: ambiguous condition subject -/
#guard_msgs in
formalized_article unrelatedSubjects retained_from .enacted2020 where
  | S competingSubjects source 58 "1"
    | NOUN .nsubj condition
      | NOUN "A" => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Agent." }
    | NOUN "B" .nsubj => model other : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Other." }
    | VERB model first := CnLaw.NKind.duty
      | VERB "X" => model act : ObjectId := ⟨"fixture.x"⟩ => { explanation := "First." }

-- The object can precede its verb. Neither order nor the ObjectId type
-- distinguishes a direct object from a recipient.
formalized_article governedAction retained_from .enacted2020 where
  | S targetFirst source 58 "1"
    | VERB model ban
      | VERB "X" => model modality : CnLaw.NKind := .prohibition => { explanation := "Prohibition." }
      | VERB
        | NOUN .obj
          | NOUN "Y" => model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }
        | VERB "Z" => model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Action." }

#guard targetFirst.model.expected.ban.effect == (.prohibition, targetFirst.act, [targetFirst.target])

/-- error: missing phrase operand -/
#guard_msgs in
formalized_article recipientAction retained_from .enacted2020 where
  | S recipientFirst source 58 "1"
    | VERB model ban
      | VERB "X" => model modality : CnLaw.NKind := .prohibition => { explanation := "Prohibition." }
      | VERB
        | NOUN .iobj
          | NOUN "Y" => model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }
        | VERB "Z" => model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Action." }

/-- error: no unique head -/
#guard_msgs in
formalized_article nestedDifferenceRule retained_from .enacted2020 where
  | S nestedDifference source 56 "1"
    | NOUN model remainder := Nat.sub
      | NUM "X" => model total : Nat := 7 => { explanation := "Whole." }
      | NOUN
        | NUM "Y" => model removed : Nat := 2 => { explanation := "Part." }

/-- error: ambiguous phrase operand -/
#guard_msgs in
formalized_article duplicateDifferenceRule retained_from .enacted2020 where
  | S duplicateDifference source 57 "1"
    | NOUN model remainder := Nat.sub
      | NUM "X" => model total : Nat := 7 => { explanation := "Whole." }
      | NUM "Y" => model total : Nat := 2 => { explanation := "Part." }

-- Same words and operator, but one endpoint has disappeared.
/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
formalized_article repeatedEndpoint retained_from .enacted2020 where
  | S repeatedPair source 53 "1"
    | NOUN "A" => model origin : Nat := 3 => { explanation := "Input." }
    | VERB
      | ADJ "before" => model relation : (Nat → Nat → Bool) := (· < ·) => { explanation := "Input." }
      | NOUN "B" => model destination : Nat := 5 => { explanation := "Input." }
      , { formalization := fun node =>
          model operands := (repeatedPair.origin, repeatedPair.origin) =>
          model checkPair :=
            (fun (_ : Unit) => match repeatedPair.operands with
              | (x, y) => repeatedPair.relation x y) => node }

-- A sibling of the predicate cannot supply its local operator.
/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
formalized_article outsideOperator retained_from .enacted2020 where
  | S detachedPair source 54 "1"
    | NOUN "A" => model origin : Nat := 3 => { explanation := "Input." }
    | ADJ "before" => model relation : (Nat → Nat → Bool) := (· < ·) => { explanation := "Input." }
    | VERB
      | NOUN "B" => model destination : Nat := 5 => { explanation := "Input." }
      , { formalization := fun node =>
          model operands := (detachedPair.origin, detachedPair.destination) =>
          model checkPair := detachedPair.relation => node }

-- A local projection does not read the sentence, even if the local
-- happens to have the sentence's name. Its initializer can still do so.
structure Replica where
  owner : ObjectId

formalized_article shadowedSummary retained_from .enacted2020 where
  | S shadowed source 17 "1"
    | NOUN "X" =>
        model owner : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Owner." }
    | NOUN as members
      | NOUN "A" =>
          model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj =>
          model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model summary := ((let shadowed : Replica := ⟨⟨"fixture.x"⟩⟩; shadowed.owner), shadowed.members) => node }

example : shadowed.model.Shape := ⟨shadowed.members⟩

formalized_article renamedSummary retained_from .enacted2020 where
  | S renamed source 17 "1"
    | NOUN "X" =>
        model owner : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Owner." }
    | NOUN as members
      | NOUN "A" =>
          model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj =>
          model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model summary := ((let otherResult : Replica := ⟨⟨"fixture.x"⟩⟩; otherResult.owner), renamed.members) => node }

example : renamed.model.Shape := ⟨renamed.members⟩

formalized_article initializerSummary retained_from .enacted2020 where
  | S outerRead source 17 "1"
    | NOUN "X" =>
        model owner : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Owner." }
    | NOUN as members
      | NOUN "A" =>
          model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj =>
          model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model summary := ((let outerRead : Replica := ⟨outerRead.owner⟩; outerRead.owner), outerRead.members) => node }

example : outerRead.model.expected.summary = (outerRead.owner, outerRead.members) := rfl

-- Each predicate reads its own action. Swapping the actions preserves
-- the words and the union of the inputs but loses both local bindings.
formalized_article pairedPredicates retained_from .enacted2020 where
  | S paired source 134 "1"
    | NOUN "A" => model actor : ObjectId := ⟨"a"⟩ => { explanation := "Actor." }
    | VERB
      | VERB "X" => model first : ObjectId := ⟨"x"⟩ => { explanation := "First." }
      , { formalization := fun node =>
          model left := (paired.actor, paired.first) => node }
    | VERB .conj
      | VERB "Y" => model second : ObjectId := ⟨"y"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model right := (paired.actor, paired.second) => node }
    | PUNCT "."

example : paired.model.Shape := ⟨paired.left, paired.right⟩
example : paired.model.expected.left = (paired.actor, paired.first) := rfl
example : paired.model.expected.right = (paired.actor, paired.second) := rfl

/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
formalized_article swappedPredicates retained_from .enacted2020 where
  | S swapped source 134 "1"
    | NOUN "A" => model actor : ObjectId := ⟨"a"⟩ => { explanation := "Actor." }
    | VERB
      | VERB "X" => model first : ObjectId := ⟨"x"⟩ => { explanation := "First." }
      , { formalization := fun node =>
          model left := (swapped.actor, swapped.second) => node }
    | VERB .conj
      | VERB "Y" => model second : ObjectId := ⟨"y"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model right := (swapped.actor, swapped.first) => node }
    | PUNCT "."

-- All three predicates have the same text. The collection and action
-- determine a query, but an unrelated detail stays local to the tree.
formalized_article groupQueryExample retained_from .enacted2020 where
  | S groupQuery source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model applies := (fun who what => groupQuery.members.contains who && what == groupQuery.act) => node }

example : groupQuery.model.Shape := ⟨groupQuery.members, groupQuery.applies⟩
#guard groupQuery.model.expected.applies ⟨"b"⟩ ⟨"x"⟩ &&
  !groupQuery.model.expected.applies ⟨"z"⟩ ⟨"x"⟩

-- Coordinated nominal results retain both typed identities. Equal lexical
-- spellings must not collapse the members or determine their order.
formalized_article coordinatedExample retained_from .enacted2020 where
  | S coordinated source 146 "1"
    | NOUN
      | NOUN
        | NOUN "A" => model leftId : ObjectId := ⟨"left"⟩ => { explanation := "Named input." }
        , { formalization := fun node => model leftValue := coordinated.leftId => node }
      | CCONJ "/"
      | NOUN .conj
        | NOUN "A" => model rightId : ObjectId := ⟨"right"⟩ => { explanation := "Named input." }
        , { formalization := fun node => model rightValue := coordinated.rightId => node }
      , { formalization := fun node =>
            model ordered := (coordinated.leftValue, coordinated.rightValue) => node }
    | PUNCT "."

example : coordinated.model.Shape := ⟨coordinated.leftValue, coordinated.rightValue⟩
#guard coordinated.ordered == ((⟨"left"⟩ : ObjectId), (⟨"right"⟩ : ObjectId))
#guard coordinated.model.expected.leftValue != coordinated.model.expected.rightValue

-- Same text. The local rightValue hides the actual right-hand member.
/-- error: the coordinated result is not read by its enclosing model -/
#guard_msgs in
formalized_article shadowedGroupExample retained_from .enacted2020 where
  | S shadowedGroup source 146 "1"
    | NOUN
      | NOUN
        | NOUN "A" => model leftId : ObjectId := ⟨"left"⟩ => { explanation := "Named input." }
        , { formalization := fun node => model leftValue := shadowedGroup.leftId => node }
      | CCONJ "/"
      | NOUN .conj
        | NOUN "A" => model rightId : ObjectId := ⟨"right"⟩ => { explanation := "Named input." }
        , { formalization := fun node => model rightValue := shadowedGroup.rightId => node }
      , { formalization := fun node =>
            model ordered := (let rightValue := shadowedGroup.leftValue; (shadowedGroup.leftValue, rightValue)) => node }
    | PUNCT "."

-- A single operand need not be wrapped in a unary conjunction.
-- The obligation and the observation come from different constituents.
open CnLaw.Organization in
formalized_article singleOperandExample retained_from .enacted2020 where
  | S singleOperand source 162 "1"
    | S model obligation := CnLaw.NKind.duty
      | NOUN
        | NOUN condition eligible
          | NOUN "A" => model eligible : ObjectId := ⟨"fixture.a"⟩ => { explanation := "Eligibility." }
      | VERB "X" => model action : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Action." }
      , { formalization := fun node =>
          model lookup := (fun (field : Lean.Name) => (singleOperand.syntax.fieldOccurrence? field).map Prod.fst) =>
          model explicitLookup := (fun (field : Lean.Name) =>
            (ClauseTree.fieldOccurrence? singleOperand.syntax field).map Prod.fst) => node }

-- Dotted and explicit receivers require the same completed tree.
#guard (singleOperand.lookup ``singleOperand.obligation).isSome &&
  singleOperand.lookup ``singleOperand.obligation == singleOperand.explicitLookup ``singleOperand.obligation &&
  (singleOperand.lookup `unknown).isNone

open CnLaw.Organization in
#guard (singleOperand.syntax.fieldOccurrence? ``singleOperand.obligation).any fun (_, part) =>
  part.value.cat.conditionGrouping.isNone &&
  (part.compileTuple `action []).toOption.isNone &&
  (part.compileTuple `eligible []).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun scope => states.all fun input =>
      singleOperand.model.expected.obligation.activeStatus (scope, input) == scope.and (plan.evaluate input)

formalized_article defaultConjunction retained_from .enacted2020 where
  | S multipleInputs source 163 "1"
    | S model outcome := CnLaw.NKind.duty
      | NOUN condition
        | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "A." }
      | NOUN condition
        | NOUN "B" => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "B." }

open CnLaw.Organization in
#guard (multipleInputs.syntax.compileTuple `first [`second]).toOption.any fun plan =>
  let states := [FactStatus.established, .negated, .undetermined]
  states.all fun a => states.all fun b =>
    plan.evaluate (a, b) == a.and b &&
    multipleInputs.outcome.activeStatus (.established, a, b) == a.and b

-- Qualifying a node name must not hide its rule from the sentence.
open CnLaw.Organization in
formalized_article nestedScopeExample retained_from .enacted2020 where
  | S nestedScope source 161 "1"
    | S model outcome := CnLaw.NKind.duty
      | NOUN .any
        | NOUN "A" => model a : ObjectId := ⟨"a"⟩ => { explanation := "A." }
        | NOUN "B" .conj => model b : ObjectId := ⟨"b"⟩ => { explanation := "B." }
      | VERB condition
        | VERB "X" => model x : ObjectId := ⟨"x"⟩ => { explanation := "X." }
      , { formalization := fun node =>
          model decision : ((ObjectId → FactStatus) → FactStatus) :=
            (fun f => nestedScope.outcome.activeStatus
              (.established, f nestedScope.a, f nestedScope.b, f nestedScope.x)) => node }

#guard nestedScope.model.expected.outcome.activeStatus
  (.established, .established, .negated, .undetermined) == .undetermined
#guard nestedScope.decision (fun k => if k == nestedScope.b then .negated else .established) == .established
#guard nestedScope.decision (fun k => if k == nestedScope.x then .negated else .established) == .negated

-- Evidence keys are scoped to their subtrees, irrespective of the POS.
formalized_article conditionRoles retained_from .enacted2020 where
  | S keyedGroup source 152 "1"
    model result : ObjectId := keyedGroup.first
    | NOUN .any
      | ADJ condition
        | ADJ "a" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | NOUN condition
        | NOUN "b" => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }

example : keyedGroup.model.Shape := ⟨keyedGroup.result⟩

-- Condition anchors and operators survive removal of every review.
private def withoutReview (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) : ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  tree.fold fun label children =>
    let strip := fun (c : ClauseCategory CnLaw.LegalModel.ReviewTypeBinding) => { c with note := none }
    match label with
    | .terminal c token => RoseTree.node (.terminal (strip c) token) children
    | .phrase c kind => RoseTree.node (.phrase (strip c) kind) children
    | .trace name c => RoseTree.node (.trace name (strip c)) children
    | .bind name c => RoseTree.node (.bind name (strip c)) children

open CnLaw.Organization in
#guard
  let check := fun (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) => (ClauseTree.conditionPlan (Facts := Unit) tree fun _ key =>
    if key == `first then some .established else none).toOption.any fun plan =>
      plan.inputs == [`first, `second] && plan.evaluate () == .established
  check keyedGroup.syntax && check (withoutReview keyedGroup.syntax)

-- The same predicate type occurs in both roles. Only the tree tells the
-- evaluator which observer to use. The review is never an evidence source.
formalized_article predicateRoles retained_from .enacted2020 where
  | S keyedPredicates source 159 "1"
    | VERB as members
      | VERB condition
        | ADV "q" .advmod => model firstQ : ObjectId := ⟨"qualifier.1"⟩ => { explanation := "Q." }
        | VERB "x" => model firstAct : ObjectId := ⟨"act.1"⟩ => { explanation := "Action." }
      | CCONJ "/" .any
      | VERB .conj condition
        | ADV "q" .advmod => model secondQ : ObjectId := ⟨"qualifier.2"⟩ => { explanation := "Q." }
        | VERB "y" => model secondAct : ObjectId := ⟨"act.2"⟩ => { explanation := "Action." }

open CnLaw.Organization in
#guard (ClauseTree.compilePredicates (withoutReview keyedPredicates.syntax)).toOption.any fun plan =>
  let only := fun (k x : ObjectId) => FactStatus.ofBool (k == x)
  let act := only keyedPredicates.firstAct
  plan.evaluate (act, only keyedPredicates.firstQ) == .established &&
  plan.evaluate (act, only keyedPredicates.secondQ) == .negated &&
  plan.evaluate (only keyedPredicates.firstQ, act) == .negated &&
  plan.evaluate (act, fun _ => .undetermined) == .undetermined

-- A positional client sees exactly the named tree plan for every input.
open CnLaw.Organization in
#guard
  let tree := withoutReview keyedGroup.syntax
  let statuses : List FactStatus := [.established, .negated, .undetermined]
  match tree.compileTuple `first [`second], tree.compileTuple `second [`first] with
  | .ok plan, .error .missingOperand =>
    plan.inputs == [`first, `second] && statuses.all fun a => statuses.all fun b =>
      plan.evaluate (a, b) == a.or b
  | _, _ => false

-- Project two independently observed groups from one case. Changing the
-- exception must not change the main condition or either group's source keys.
open CnLaw.Organization in
#guard
  let statuses : List FactStatus := [.established, .negated, .undetermined]
  let tree := withoutReview keyedGroup.syntax
  (tree.compileTuple `first [`second]).toOption.any fun group =>
    let main := group.contramap (Prod.fst (β := FactStatus × FactStatus))
    let except := group.contramap (Prod.snd (α := FactStatus × FactStatus))
    let rule := main.toRule CnLaw.NKind.prohibition (exceptionPlan := some except)
    main.inputs == [`first, `second] && except.inputs == main.inputs &&
      statuses.all fun a => statuses.all fun b => statuses.all fun x => statuses.all fun y =>
        let facts := ((a, b), (x, y))
        rule.applies facts == a.or b && rule.blocked facts == x.or y &&
          rule.activeStatus facts == (a.or b).and (x.or y).not

-- Both branches use the same realized tree, but read independent evidence.
-- An exception is subtracted only from this rule, never from the original facts.
open CnLaw.Organization in
#guard
  let query := fun (isException : Bool) =>
    keyedGroup.syntax.conditionPlan fun (facts : Nat × Option Bool × FactStatus) key =>
      if key == `first then
        if isException then facts.2.1.map FactStatus.ofBool
        else some (FactStatus.ofBool (facts.1 ≥ 3))
      else if key == `second then some .negated else none
  match query false, query true with
  | .ok applies, .ok exceptionPlan =>
    let rule := applies.toRule (CnLaw.NKind.right, keyedGroup.first) (fun facts => [facts.2.2])
    let limited := applies.toRule rule.effect (fun facts => [facts.2.2]) (some exceptionPlan)
    applies.inputs == [`first, `second] &&
      rule.activeStatus (3, none, .established) == .established &&
      limited.activeStatus (3, none, .established) == .undetermined &&
      limited.activeStatus (3, some true, .established) == .negated &&
      limited.activeStatus (3, some false, .established) == .established &&
      limited.activeStatus (2, some false, .established) == .negated &&
      limited.activeStatus (3, some false, .negated) == .negated
  | _, _ => false

-- The relation is a typed input, independent of the syntax of its body.
-- Each side reads its own evidence and retains its source identity.
open CnLaw.Organization in
#guard
  let left : CompiledCondition FactStatus := ⟨id, [`left]⟩
  let right : CompiledCondition FactStatus := ⟨id, [`right]⟩
  let plan := fun op => left.combine op (right.atNode true)
  let facts := (FactStatus.established, fun key : Bool => if key then FactStatus.undetermined else .negated)
  let run := fun op => ((plan op).toRule CnLaw.NKind.right).activeStatus facts
  (plan FactStatus.and).inputs == [`left, `right] &&
    run FactStatus.and == .undetermined && run FactStatus.or == .established &&
    run (fun a b => let observed := b; a.and observed) == run FactStatus.and &&
    run (fun a b => a.and b.not) == .undetermined

-- Splitting the first observation preserves the rest of the case,
-- including its type. The two operations need not commute or associate.
open CnLaw.Organization in
example (outer inner : FactStatus → FactStatus → FactStatus)
    (a b : FactStatus) (read : Nat → FactStatus) :
    ((CompiledCondition.fact.combine outer (CompiledCondition.fact.atNode (3 : Nat))).splitFirst
      inner).evaluate (a, b, read) = outer (inner a b) (read 3) := rfl

-- Swapping the case changes both reads together. Positive evidence
-- from two different cases cannot satisfy a conjunction in either case.
open CnLaw.Organization in
#guard
  let left : CompiledCondition FactStatus := ⟨id, [`left]⟩
  let right : CompiledCondition FactStatus := ⟨id, [`right]⟩
  let test := fun op => (left.atNode true).sameCase op (right.atNode false)
  let separate := fun (event key : Bool) => if event == key then FactStatus.established else .negated
  (test FactStatus.and).inputs == [`left, `right] &&
    (test FactStatus.and).evaluate (fun _ => .established) == .established &&
    (test FactStatus.and).evaluate (fun k => if k then .undetermined else .established) == .undetermined &&
    [true, false].all fun event =>
      (test FactStatus.and).evaluate (separate event) == .negated &&
      (test FactStatus.or).evaluate (separate event) == .established

-- An unsupported reading cannot decide even a negative scope observation.
open CnLaw.Organization in
#guard
  let input : CompiledCondition FactStatus := ⟨id, [`observed]⟩
  let plan := input.withScope
  let run := fun supported => ((plan.underReading supported).toRule CnLaw.NKind.right).activeStatus
  (plan.underReading false).inputs == [`observed] &&
    [.established, .negated, .undetermined].all fun scope =>
      [.established, .negated, .undetermined].all fun fact =>
        run true (scope, fact) == scope.and fact &&
        run false (scope, fact) == .undetermined

-- Scope stays outside the chosen group. Negation must not negate scope.
open CnLaw.Organization in
example (scope a b : FactStatus) (group : ConditionGrouping) :
    (CompiledCondition.fact.prepend group).withScope.evaluate (scope, a, b) =
      scope.and (group.combinePair a b) := by rfl

open CnLaw.Organization in
#guard
  let run := fun group => (CompiledCondition.fact.prepend group).withScope.evaluate
  run .all (.established, .established, .undetermined) == .undetermined &&
    run .any (.established, .established, .undetermined) == .established &&
    run .any (.negated, .negated, .established) == .negated &&
    run (.not .all) (.negated, .negated, .negated) == .negated

-- Scope is a separate prerequisite even when every operand is required.
open CnLaw.Organization in
example (s a b c : FactStatus) :
    ((CompiledCondition.fact.prepend .all).prepend .all).withScope.evaluate (s, a, b, c) =
      s.and ((a.and b).and c) := by
  cases a <;> cases b <;> cases c <;> rfl

open CnLaw.Organization in
example (s a b c : FactStatus) :
    ((CompiledCondition.fact.prepend .all).prepend .all).withScope.evaluate (s, a, b, c) =
      FactStatus.all [s, a, b, c] := by
  cases a <;> cases b <;> cases c <;> rfl

-- Same observation, two different participants. Missing evidence stays unknown.
open CnLaw.Organization in
#guard
  let read := fun (key : ObjectId) => FactStatus.ofBool (key == keyedGroup.first)
  let run := fun (key : ObjectId) => (CompiledCondition.fact.atNode key).withScope.evaluate
  run keyedGroup.first (.established, read) == .established &&
    run keyedGroup.second (.established, read) == .negated &&
    run keyedGroup.first (.undetermined, read) == .undetermined &&
    run keyedGroup.first (.established, fun _ => .undetermined) == .undetermined

-- All nine evidence combinations and any effect, including an actual
-- actor-specific fact supplied by the caller, agree with the old rule.
open CnLaw.Organization in
example (scope observed : FactStatus) (effect : α) :
    (CompiledCondition.fact.withScope.toRule effect).conclusion (scope, observed) =
      (CnLaw.RulePair.Rule.conclusion
        { applies := fun (s, f) => FactStatus.and s f
          blocked := fun _ => .negated
          effect := effect } (scope, observed)) := by
  cases scope <;> cases observed <;> rfl

open CnLaw.Organization in
#guard
  (keyedGroup.syntax.conditionPlan (Facts := Bool) fun present key =>
    if key == `first then some (FactStatus.ofBool present) else none).toOption.any fun plan =>
      let limitedPlan := plan.withScope
      limitedPlan.inputs == [`first, `second] &&
        limitedPlan.evaluate (.negated, true) == .negated &&
        limitedPlan.evaluate (.established, true) == .established &&
        limitedPlan.evaluate (.established, false) == .undetermined &&
        limitedPlan.evaluate (.undetermined, true) == .undetermined

-- Distinct legal effects are evaluated separately. An exception to
-- one of them does not imply priority or a new effect for the others.
open CnLaw.Organization in
#guard
  let duty := CompiledCondition.fact.toRule CnLaw.NKind.duty
  let limited := CompiledCondition.fact.toRule CnLaw.NKind.power
    (exceptionPlan := some CompiledCondition.fact)
  let right := CompiledCondition.fact.toRule CnLaw.NKind.right
  let check : FactStatus → List (Except FactStatus CnLaw.NKind) := fun status => [duty, limited, right].map fun rule => rule.conclusion status
  match check .established, check .undetermined, check .negated with
  | [.ok .duty, .error .negated, .ok .right],
    [.error .undetermined, .error .undetermined, .error .undetermined],
    [.error .negated, .error .negated, .error .negated] => true
  | _, _, _ => false

-- A dependent rule cannot bypass the supplied rule's exception, or
-- inherit its effect. Unknown evidence on either side remains unknown.
open CnLaw.Organization in
#guard
  let premise := CompiledCondition.fact.toRule CnLaw.NKind.right
  let run := fun block =>
    let actual := { premise with blocked := fun _ => block }
    let duty := (CompiledCondition.ofRule actual).withScope.toRule CnLaw.NKind.duty
    duty.conclusion (.established, .established)
  match run .negated, run .established, run .undetermined with
  | .ok .duty, .error .negated, .error .undetermined => true
  | _, _, _ => false

-- Only the selected members participate. The reduction is supplied by
-- the interpretation and changes neither the observations nor their keys.
open CnLaw.Organization in
#guard
  let base : CompiledCondition FactStatus := ⟨id, [`observed]⟩
  let evidence := fun n : Nat => if n == 1 then FactStatus.established else .undetermined
  let plan := base.atNodes [1, 2] FactStatus.any
  plan.inputs == [`observed] && plan.evaluate evidence == .established &&
    (base.atNodes [1, 2] FactStatus.all).evaluate evidence == .undetermined &&
    (base.atNodes [2, 3] FactStatus.any).evaluate evidence == .undetermined

/-- error: condition must name a unique operand within this scope -/
#guard_msgs in
formalized_article rejectedStandalone4 retained_from .enacted2020 where
  | S rejected source 904 "1"
    | NOUN .any
      | ADJ condition second
        | ADJ "a" => model first : ObjectId := ⟨"a"⟩ => {}
      | NOUN condition second
        | NOUN "b" => model second : ObjectId := ⟨"b"⟩ => {}

-- A second argument cannot be discarded as though it were an adjunct.
/-- error: condition must name a unique operand within this scope -/
#guard_msgs in
formalized_article rejectedStandalone5 retained_from .enacted2020 where
  | S rejected source 905 "1"
    | NOUN condition
      | VERB .obj
        | VERB "a" => model first : ObjectId := ⟨"a"⟩ => {}
      | NOUN "b" => model second : ObjectId := ⟨"b"⟩ => {}

-- Relation arguments are part of the returned model. Its operator is not.
formalized_article relationArguments retained_from .enacted2020 where
  | S governedPair source 150 "1"
    | NOUN
      | ADJ "Q" => model qualifier : ObjectId := ⟨"q"⟩ => { explanation := "Modifier." }
      | NOUN "A" => model origin : ObjectId := ⟨"a"⟩ => { explanation := "Origin." }
    | VERB
      | VERB "X" => model link : ObjectId := ⟨"x"⟩ => { explanation := "Relation." }
      | NOUN "B" => model target : ObjectId := ⟨"b"⟩ => { explanation := "Target." }
      , { formalization := fun node =>
          model edge : (ObjectRelation Bool (ObjectId ⊕ ObjectId) ObjectId) :=
            (let endpoints : Bool → ObjectId ⊕ ObjectId := fun role =>
               if role then .inl governedPair.origin else .inr governedPair.target
             ⟨endpoints, governedPair.link⟩) => node }

example : governedPair.model.Shape := ⟨governedPair.origin, governedPair.target⟩

/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
formalized_article ambiguousArguments retained_from .enacted2020 where
  | S competingPair source 151 "1"
    | NOUN
      | ADJ "Q" => model qualifier : ObjectId := ⟨"q"⟩ => { explanation := "Modifier." }
      | NOUN "A" => model origin : ObjectId := ⟨"a"⟩ => { explanation := "Origin." }
    | VERB
      | VERB "X" => model link : ObjectId := ⟨"x"⟩ => { explanation := "Relation." }
      | NOUN "B" => model target : ObjectId := ⟨"b"⟩ => { explanation := "Target." }
      , { formalization := fun node =>
          model edge : (ObjectRelation Bool (ObjectId ⊕ ObjectId) ObjectId) :=
            ⟨(fun role => if role then .inl competingPair.origin else .inr competingPair.target),
              competingPair.link⟩ =>
          model reverseEdge : (ObjectRelation Bool (ObjectId ⊕ ObjectId) ObjectId) :=
            ⟨(fun role => if role then .inl competingPair.target else .inr competingPair.origin),
              competingPair.link⟩ => node }

-- A standalone norm kind survives a case evaluator that reads all lexical inputs.
open CnLaw.Organization in
formalized_article normAndEvidence retained_from .enacted2020 where
  | S casePolicy source 148 "1"
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      | NOUN "A" => model item : ObjectId := ⟨"a"⟩ => { explanation := "Item." }
      , { formalization := fun node =>
          model kind : NKind := .purpose =>
          model assess : (FactStatus → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun force facts => force.and (facts casePolicy.act casePolicy.item)) => node }

example : casePolicy.model.Shape := ⟨NKind.purpose⟩
#guard casePolicy.model.expected.kind == .purpose &&
  casePolicy.assess .established (fun _ _ => .undetermined) == .undetermined

-- Two kinds do not identify a unique modality. Keep the independent evaluation.
open CnLaw.Organization in
formalized_article twoNorms retained_from .enacted2020 where
  | S twoPolicies source 149 "1"
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      | NOUN "A" => model item : ObjectId := ⟨"a"⟩ => { explanation := "Item." }
      , { formalization := fun node =>
          model other : NKind := .duty =>
          model kind : NKind := .purpose =>
          model assess : (FactStatus → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun force facts => force.and (facts twoPolicies.act twoPolicies.item)) => node }

example : twoPolicies.model.Shape := ⟨twoPolicies.assess⟩

-- Only the domain of a unique partial evidence query supplies fields.
-- The repeated act is an alias. The observation is used only in the answer.
open CnLaw.Organization in
formalized_article guardedExample retained_from .enacted2020 where
  | S guardedCase source 146 "1"
    | NOUN "A" .nsubj => model agent : ObjectId := ⟨"a"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      | VERB "X" => model repeated := guardedCase.act => { explanation := "Same act." }
      | NOUN "B" => model observation : ObjectId := ⟨"b"⟩ => { explanation := "Evidence." }
      , { formalization := fun node =>
          model checkAt : (ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) → Option FactStatus) :=
            (fun who what facts =>
              let applicable := who == guardedCase.agent && what == guardedCase.repeated
              if applicable
              then some (facts who guardedCase.observation) else none) => node }

example : guardedCase.model.Shape := ⟨guardedCase.agent, guardedCase.act⟩
#guard
  let check := fun (m : guardedCase.model.Shape) => guardedCase.checkAt m.agent m.act (fun _ _ => .undetermined)
  let m := guardedCase.model.expected
  check m == some .undetermined && check { m with agent := m.act } == none &&
    check { m with act := m.agent } == none

-- Two different guards must not silently expose either operand.
open CnLaw.Organization in
formalized_article competingDomains retained_from .enacted2020 where
  | S guardedChoices source 147 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model leftAt : (ObjectId → (ObjectId → ObjectId → FactStatus) → Option FactStatus) :=
            (fun who facts => if who == guardedChoices.first then some (facts who guardedChoices.act) else none) =>
          model rightAt : (ObjectId → (ObjectId → ObjectId → FactStatus) → Option FactStatus) :=
            (fun who facts => if who == guardedChoices.second then some (facts who guardedChoices.act) else none) => node }

example : guardedChoices.model.Shape := ⟨guardedChoices.members⟩

-- The query refines one decision per action. Preserve the decision as a
-- function, so that callers can supply facts different from the example.
open CnLaw.Organization in
formalized_article actionDecisionExample retained_from .enacted2020 where
  | S actionDecision source 145 "1"
    | NOUN "A" => model agent : ObjectId := ⟨"a"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model gate := FactStatus.and =>
          model verifyAt : (FactStatus → (ObjectId → ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
            (fun scope facts => [(actionDecision.act, actionDecision.gate scope
              (facts actionDecision.agent actionDecision.act))]) => node }

example : actionDecision.model.Shape := ⟨actionDecision.gate⟩
#guard actionDecision.model.expected.gate .established .undetermined == .undetermined
#guard actionDecision.verifyAt .negated (fun _ _ => .established) == [(⟨"x"⟩, .negated)]

-- Adding an observer to the case query does not change the decision
-- that a caller can evaluate with its own evidence.
open CnLaw.Organization in
formalized_article refinedEvidenceExample retained_from .enacted2020 where
  | S refinedEvidence source 145 "1"
    | NOUN "A" => model agent : ObjectId := ⟨"a"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model decideFor : (ObjectId → (ObjectId → FactStatus) → FactStatus) :=
            (fun who fact => if who == refinedEvidence.agent then fact refinedEvidence.act else .negated) =>
          model verifyAt : (ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun who event facts => decideFor who (facts event)) => node }

example : refinedEvidence.model.Shape := ⟨refinedEvidence.decideFor⟩
#guard refinedEvidence.model.expected.decideFor ⟨"b"⟩ (fun _ => .established) == .negated
#guard refinedEvidence.verifyAt ⟨"a"⟩ ⟨"e"⟩
    (fun event act => if event == ⟨"e"⟩ && act == ⟨"x"⟩ then .established else .undetermined) == .established

/-- error: inferred sentence result is not read by its query -/
#guard_msgs in
open CnLaw.Organization in
formalized_article shadowDecisionExample retained_from .enacted2020 where
  | S shadowDecision source 145 "1"
    | NOUN "A" => model agent : ObjectId := ⟨"a"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model decideFor : (ObjectId → (ObjectId → FactStatus) → FactStatus) :=
            (fun who fact => if who == shadowDecision.agent then fact shadowDecision.act else .negated) =>
          model verifyAt : (ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun who event facts =>
              let decideFor := fun (_ : ObjectId) (_ : ObjectId → FactStatus) => FactStatus.established
              decideFor who (facts event)) => node }

-- Unary evidence and a relation over two objects have distinct domains.
-- Neither the product spine nor the reducer's arrow is written at the node.
private abbrev EvidencePair := CnLaw.Organization.FactStatus × CnLaw.Organization.FactStatus
private abbrev CombineEvidence :=
  CnLaw.Organization.FactStatus × EvidencePair → CnLaw.Organization.FactStatus

open CnLaw.Organization in
formalized_article groupedEvidenceExample retained_from .enacted2020 where
  | S groupedEvidence source 145 "1"
    | NOUN "A" => model agent : ObjectId := ⟨"a"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model decideFor : CombineEvidence :=
            (fun (a, b, c) => a.and (b.or c)) =>
          model verifyAt : ((ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun facts => groupedEvidence.decideFor (facts groupedEvidence.agent groupedEvidence.act,
              .negated, .established)) => node }

example : groupedEvidence.model.Shape := ⟨groupedEvidence.decideFor⟩
#guard groupedEvidence.model.expected.decideFor (.established, .negated, .undetermined) == .undetermined
#guard groupedEvidence.verifyAt (fun _ _ => .negated) == .negated


-- A mixed product is not a reduction. The local helper is independent
-- of the homonymous model and must not promote it into the sentence.
open CnLaw.Organization in
formalized_article mixedEvidenceExample retained_from .enacted2020 where
  | S mixedEvidence source 145 "1"
    | NOUN "A" => model agent : ObjectId := ⟨"a"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model decideFor : (FactStatus × FactStatus × Bool → FactStatus) :=
            (fun (a, b, c) => if c then a else b) =>
          model verifyAt : ((ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun facts =>
              let decideFor := fun (x : FactStatus × FactStatus × Bool) => x.1
              decideFor (facts mixedEvidence.agent mixedEvidence.act, .established, false)) => node }

example : mixedEvidence.model.Shape := ⟨mixedEvidence.verifyAt⟩
#guard mixedEvidence.model.expected.verifyAt (fun _ _ => .negated) == .negated

-- Two equally typed reductions belong to distinct clauses.
open CnLaw.Organization in
formalized_article parallelEvidenceExample retained_from .enacted2020 where
  | S parallelEvidence source 160 "1"
    | S
      | VERB
        | NOUN "A" => model a : ObjectId := ⟨"a"⟩ => { explanation := "A." }
        | VERB "X" => model x : ObjectId := ⟨"x"⟩ => { explanation := "X." }
        , { formalization := fun node =>
            model first : CombineEvidence := (fun (a, b, c) => a.and (b.or c)) =>
            model leftAt : ((ObjectId → FactStatus) → FactStatus) :=
              (fun f => parallelEvidence.first (f parallelEvidence.a, f parallelEvidence.x, .negated)) => node }
    | S
      | VERB
        | NOUN "B" => model b : ObjectId := ⟨"b"⟩ => { explanation := "B." }
        | VERB "Y" => model y : ObjectId := ⟨"y"⟩ => { explanation := "Y." }
        , { formalization := fun node =>
            model second : (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (a, b, c) => a.or (b.and c)) =>
            model rightAt : ((ObjectId → FactStatus) → FactStatus) :=
              (fun f => parallelEvidence.second (f parallelEvidence.b, f parallelEvidence.y, .established)) => node }

example : parallelEvidence.model.Shape := ⟨parallelEvidence.first, parallelEvidence.second⟩
#guard parallelEvidence.model.expected.first (.negated, .established, .established) == .negated
#guard parallelEvidence.model.expected.second (.negated, .established, .established) == .established
#guard parallelEvidence.leftAt (fun key => if key == ⟨"a"⟩ then .negated else .established) == .negated
#guard parallelEvidence.rightAt (fun key => if key == ⟨"b"⟩ then .negated else .established) == .established

-- A second unary reader prevents automatic choice between interpretations.
open CnLaw.Organization in
formalized_article unaryEvidenceExample retained_from .enacted2020 where
  | S unaryEvidence source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model rule := (let effect := unaryEvidence.act; ruleFor effect) =>
          model checkOne : ((ObjectId → FactStatus) → FactStatus) :=
            (fun facts => unaryEvidence.rule.activeStatus (facts unaryEvidence.manner)) =>
          model checkTwo : ((ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun facts => unaryEvidence.rule.activeStatus (facts unaryEvidence.act unaryEvidence.manner)) => node }

example : unaryEvidence.model.expected.checkOne = unaryEvidence.checkOne := rfl
#guard unaryEvidence.model.expected.checkOne (fun _ => .undetermined) == .undetermined

-- Aliasing either the observer or the whole query preserves arity.
private abbrev UnaryObservation := ObjectId → CnLaw.Organization.FactStatus
private abbrev UnaryCheck := UnaryObservation → CnLaw.Organization.FactStatus

-- Neither the query source nor the field name mentions the kernel operation.
private abbrev observeRule {α : Type}
    (rule : CnLaw.RulePair.Rule CnLaw.Organization.FactStatus α CnLaw.Organization.FactStatus)
    (fact : CnLaw.Organization.FactStatus) := rule.activeStatus fact

-- Both inferred record projections and declared list projections must
-- keep the same evidence query when written with local dot notation.
open CnLaw.Organization in
formalized_article projectedEvidenceExample retained_from .enacted2020 where
  | S projectedEvidence source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model binding := (PropertyAttribution.mk projectedEvidence.act projectedEvidence.manner) =>
          model pairs : List (ObjectId × ObjectId) := [(projectedEvidence.binding.subject, projectedEvidence.binding.property)] =>
          model rule :=
            (let effects := projectedEvidence.pairs.map Prod.fst
             ruleFor (projectedEvidence.binding.property, effects)) =>
          model checkOne : UnaryCheck :=
            (fun facts => observeRule projectedEvidence.rule (facts projectedEvidence.manner)) =>
          model checkTwo : ((ObjectId → UnaryObservation) → FactStatus) :=
            (fun facts => projectedEvidence.rule.activeStatus (facts projectedEvidence.act projectedEvidence.manner)) => node }

example : projectedEvidence.model.expected.checkOne = projectedEvidence.checkOne := rfl
#guard projectedEvidence.model.expected.checkOne (fun _ => .undetermined) == .undetermined

example : projectedEvidence.rule.effect =
    (projectedEvidence.manner, [projectedEvidence.act]) := rfl

open CnLaw.Organization in
formalized_article ambiguousEvidenceExample retained_from .enacted2020 where
  | S ambiguousEvidence source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model rule := (ruleFor ambiguousEvidence.act) =>
          model checkOne : ((ObjectId → FactStatus) → FactStatus) :=
            (fun facts => ambiguousEvidence.rule.activeStatus (facts ambiguousEvidence.manner)) =>
          model checkTwo : (UnaryObservation → FactStatus) :=
            (fun facts => observeRule ambiguousEvidence.rule (facts ambiguousEvidence.act)) => node }

example : ambiguousEvidence.model.Shape := ⟨ambiguousEvidence.members, ambiguousEvidence.rule⟩

-- An ordinary field with the same spelling does not make a rule.
open CnLaw.Organization in
structure Observation where
  act : ObjectId
  activeStatus : FactStatus → FactStatus

open CnLaw.Organization in
formalized_article sameSpellingExample retained_from .enacted2020 where
  | S sameSpelling source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model rule := (Observation.mk sameSpelling.act id) =>
          model checkOne : ((ObjectId → FactStatus) → FactStatus) :=
            (fun facts => sameSpelling.rule.activeStatus (facts sameSpelling.manner)) =>
          model checkTwo : ((ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun facts => sameSpelling.rule.activeStatus (facts sameSpelling.act sameSpelling.manner)) => node }

example : sameSpelling.model.Shape := ⟨sameSpelling.members⟩

-- The source name still occurs, but the receiver now blocks every case.
/-- error: inferred evidence query does not evaluate its source rule -/
#guard_msgs in
open CnLaw.Organization in
formalized_article differentReceiverExample retained_from .enacted2020 where
  | S differentReceiver source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model rule := (ruleFor differentReceiver.act) =>
          model checkOne : ((ObjectId → FactStatus) → FactStatus) :=
            (fun facts =>
              let other := ruleFor differentReceiver.rule.effect differentReceiver.rule.applies (some fun _ => .established)
              observeRule other (facts differentReceiver.manner)) => node }

-- Only an actual dependency makes the shared pair the result. A copy
-- or a shadowing let has the same behavior but does not read that pair.
formalized_article sharedDataExample retained_from .enacted2020 where
  | S sharedData source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model payload := (sharedData.members, sharedData.act) =>
          model applies := (fun (who what : ObjectId) => payload.1.contains who && what == payload.2) => node }

example : sharedData.model.Shape := ⟨sharedData.members, sharedData.payload⟩
#guard sharedData.applies ⟨"a"⟩ ⟨"x"⟩ && !sharedData.applies ⟨"z"⟩ ⟨"x"⟩

-- A rule can itself be a predicate. Evaluating facts does not replace the rule.
formalized_article functionalRuleExample retained_from .enacted2020 where
  | S functionalRule source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model required := (fun (who what : ObjectId) =>
            functionalRule.members.contains who && what == functionalRule.act) =>
          model establishedAt := (fun (fact : Option Bool) (who what : ObjectId) =>
            if functionalRule.required who what && functionalRule.manner == ⟨"z"⟩ then fact else some false) => node }

example : functionalRule.model.Shape := ⟨functionalRule.members, functionalRule.required⟩
#guard functionalRule.establishedAt none ⟨"a"⟩ ⟨"x"⟩ == none
#guard functionalRule.establishedAt (some true) ⟨"a"⟩ ⟨"x"⟩ == some true
#guard functionalRule.establishedAt (some true) ⟨"z"⟩ ⟨"x"⟩ == some false

-- Reusing a computed bound in an authority keeps it addressable without
-- adding a second, independently replaceable field to the sentence.
open CnLaw.VotingThreshold in
formalized_article boundedRuleExample retained_from .enacted2020 where
  | S boundedRule source 135 "1"
    | NOUN "A" => model actor : ObjectId := ⟨"a"⟩ => { explanation := "Actor." }
    | CCONJ "&"
    | VERB
      | NOUN model limit
        | NUM "B" => model ratio : (Nat × Nat) := (1, 5) => { explanation := "Fraction." }
        | ADV "Z" => model boundary : ThresholdKind := .ge => { explanation := "Inclusive." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Action." }
      , { formalization := fun node =>
          model authority := (boundedRule.actor, boundedRule.act, boundedRule.limit) =>
          model applies := (fun (who what : ObjectId) (votes total : Nat) =>
            let (owner, action, bound) := authority
            who == owner && what == action && bound.meets votes total) => node }

example : boundedRule.model.Shape := ⟨boundedRule.authority⟩
example : boundedRule.model.expected.authority.2.2 = boundedRule.limit := rfl
#guard boundedRule.applies ⟨"a"⟩ ⟨"x"⟩ 1 5
#guard !boundedRule.applies ⟨"x"⟩ ⟨"a"⟩ 1 5 && !boundedRule.applies ⟨"a"⟩ ⟨"x"⟩ 1 6

-- The same bound can instead be the direct subject of two queries.
open CnLaw.VotingThreshold in
formalized_article boundQueriesExample retained_from .enacted2020 where
  | S boundQueries source 58 "1"
    | VERB
      | NUM "X" => model limit := strictHalf => { explanation := "Strict majority." }
      | VERB "Y" => model act : ObjectId := ⟨"vote"⟩ => { explanation := "Action." }
      , { formalization := fun node =>
          model meets := (fun yes total => limit.meets yes total) =>
          model forAction := (fun (action : ObjectId) yes total =>
            action == boundQueries.act && limit.meets yes total) => node }

example : boundQueries.model.Shape := ⟨boundQueries.limit⟩
#guard !boundQueries.meets 2 4 && boundQueries.forAction ⟨"vote"⟩ 3 4
#guard !boundQueries.forAction ⟨"other"⟩ 3 4

/-- error: the sentence needs a unique result or a model on the owning phrase -/
#guard_msgs in
open CnLaw.VotingThreshold in
formalized_article ambiguousBoundExample retained_from .enacted2020 where
  | S ambiguousBound source 58 "1"
    | VERB
      | NUM "X" => model first := strictHalf => { explanation := "First." }
      | NUM "Y" => model second := strictHalf => { explanation := "Second." }
      , { formalization := fun node =>
          model either := (fun yes total => first.meets yes total || second.meets yes total) =>
          model both := (fun yes total => first.meets yes total && second.meets yes total) => node }

formalized_article copiedDataExample retained_from .enacted2020 where
  | S copiedData source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model payload := (copiedData.members, copiedData.act) =>
          model applies := (fun (who what : ObjectId) => copiedData.members.contains who && what == copiedData.act) => node }

example : copiedData.model.Shape := ⟨copiedData.members⟩
#guard copiedData.applies ⟨"a"⟩ ⟨"x"⟩

formalized_article shadowedDataExample retained_from .enacted2020 where
  | S shadowedData source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model payload := (shadowedData.members, shadowedData.act) =>
          model applies := (fun (who what : ObjectId) => let payload := (shadowedData.members, shadowedData.act); payload.1.contains who && what == payload.2) => node }

example : shadowedData.model.Shape := ⟨shadowedData.members⟩
#guard shadowedData.applies ⟨"a"⟩ ⟨"x"⟩

-- Even a value-equal literal does not read the collection.
formalized_article detachedQueryExample retained_from .enacted2020 where
  | S detachedQuery source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model applies := (fun who what => ([⟨"a"⟩, ⟨"b"⟩] : List ObjectId).contains who && what == detachedQuery.act) => node }

example : detachedQuery.model.Shape := ⟨detachedQuery.members⟩

-- Two answers on one predicate cannot implicitly choose each other's role.
formalized_article ambiguousQueryExample retained_from .enacted2020 where
  | S ambiguousQuery source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | ADV "Z" => model manner : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model applies := (fun who what => ambiguousQuery.members.contains who && what == ambiguousQuery.act) =>
          model alternative := (fun who what => ambiguousQuery.members.contains who && what != ambiguousQuery.act) => node }

example : ambiguousQuery.model.Shape := ⟨ambiguousQuery.members⟩
#guard ambiguousQuery.applies ⟨"a"⟩ ⟨"x"⟩ && !ambiguousQuery.alternative ⟨"a"⟩ ⟨"x"⟩

-- Both groups have the same type. Each predicate must consume its own group.
formalized_article localGroupsExample retained_from .enacted2020 where
  | S localGroups source 136 "1"
    | VERB
      | VERB "X" => model actX : ObjectId := ⟨"X"⟩ => { explanation := "Act." }
      | ADV "Z" => model mannerX : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | NOUN as lefts
        | NOUN "A" => model one : ObjectId := ⟨"A"⟩ => { explanation := "First." }
        | CCONJ "&"
        | NOUN "B" .conj => model two : ObjectId := ⟨"B"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model checkLeft := (fun who what => localGroups.lefts.contains who && what == localGroups.actX) => node }
    | VERB .conj
      | VERB "Y" => model actY : ObjectId := ⟨"Y"⟩ => { explanation := "Act." }
      | ADV "Z" => model mannerY : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | NOUN as rights
        | NOUN "C" => model three : ObjectId := ⟨"C"⟩ => { explanation := "First." }
        | CCONJ "&"
        | NOUN "D" .conj => model four : ObjectId := ⟨"D"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model checkRight := (fun who what => localGroups.rights.contains who && what == localGroups.actY) => node }

#guard localGroups.model.expected.checkLeft ⟨"A"⟩ ⟨"X"⟩ &&
  localGroups.model.expected.checkRight ⟨"C"⟩ ⟨"Y"⟩ &&
  !localGroups.model.expected.checkLeft ⟨"C"⟩ ⟨"X"⟩

formalized_article swappedGroupsExample retained_from .enacted2020 where
  | S swappedGroups source 136 "1"
    | VERB
      | VERB "X" => model actX : ObjectId := ⟨"X"⟩ => { explanation := "Act." }
      | ADV "Z" => model mannerX : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | NOUN as lefts
        | NOUN "A" => model one : ObjectId := ⟨"A"⟩ => { explanation := "First." }
        | CCONJ "&"
        | NOUN "B" .conj => model two : ObjectId := ⟨"B"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model checkLeft := (fun who what => swappedGroups.rights.contains who && what == swappedGroups.actX) => node }
    | VERB .conj
      | VERB "Y" => model actY : ObjectId := ⟨"Y"⟩ => { explanation := "Act." }
      | ADV "Z" => model mannerY : ObjectId := ⟨"z"⟩ => { explanation := "Detail." }
      | NOUN as rights
        | NOUN "C" => model three : ObjectId := ⟨"C"⟩ => { explanation := "First." }
        | CCONJ "&"
        | NOUN "D" .conj => model four : ObjectId := ⟨"D"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model checkRight := (fun who what => swappedGroups.lefts.contains who && what == swappedGroups.actY) => node }

example : swappedGroups.model.Shape := ⟨swappedGroups.lefts, swappedGroups.rights⟩

-- A collection within the first phrase supplies a direct sentence result.
-- Moving the same calculation down into the collection keeps it local.
formalized_article nestedSummary retained_from .enacted2020 where
  | S outerSummary source 132 "1"
    | NOUN
      | NOUN as members
        | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
        | CCONJ "&"
        | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model summary := (outerSummary.act, outerSummary.members) =>
          model part := outerSummary.members =>
          model checkAct := (fun act => act == outerSummary.act && !outerSummary.part.isEmpty) => node }

example : outerSummary.model.Shape := ⟨outerSummary.members, outerSummary.summary⟩
#guard outerSummary.checkAct outerSummary.act

example : outerSummary.model.expected.summary =
    (outerSummary.act, [outerSummary.first, outerSummary.second]) := rfl
example : outerSummary.model.expected.members = outerSummary.members := rfl

formalized_article nestedLocal retained_from .enacted2020 where
  | S innerSummary source 133 "1"
    | NOUN
      | NOUN as members
        | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
        | CCONJ "&"
        | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
        , { formalization := fun node =>
            model summary := (innerSummary.act, innerSummary.members) => node }
    | VERB
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }

example : innerSummary.model.Shape := ⟨innerSummary.members⟩
example : innerSummary.summary = (innerSummary.act, innerSummary.members) := rfl

/- The author can explain a connector without restating its direct syntax
relation. The surrounding phrase must still have a direct conjunct. -/
formalized_article reviewedExample retained_from .enacted2020 where
  | S described source 6 "1"
    | NOUN as names
      | NOUN "A" =>
          model left : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "+", { explanation := "Together." }
      | NOUN "B" .conj =>
          model right : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }

#guard described.components.any fun word =>
  word.text == "+" && word.explanation == "Together." &&
    word.scopeFacets.any (fun facet => facet.description == "A+B")

/- Syntactic scope is local. It does not supply edition dates or a
legal interpretation for a modifier. -/
formalized_article modifierExample retained_from .enacted2020 where
  | S qualified source 7 "1"
    model headValue : ObjectId := qualified.target
    | NOUN
      | NOUN .adjunction
        | ADP "of"
        | NOUN "A" =>
            model entity : ObjectId := ⟨"fixture.a"⟩ => { explanation := "Entity." }
        | PART "x", { explanation := "Local modifier." }
      | NOUN "B" =>
          model target : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Target." }

example : qualified.model.expected.headValue = (⟨"fixture.b"⟩ : ObjectId) := rfl
#guard qualified.headValue != qualified.entity
#guard (qualified.components.filter fun w => ["of", "x"].contains w.text).map
    (fun w => w.scopeFacets.map (·.description)) == [["ofAx"], ["ofAx"]]
#guard qualified.components.any (fun w => w.text == "x" && w.explanation == "Local modifier.")

/- Identical punctuation has different scope before a conjunct and
before an object. Neither token supplies a logical operator. -/
formalized_article separatorExample retained_from .enacted2020 where
  | S separators source 29 "1"
    model operands : (ObjectId × ObjectId × ObjectId) := (separators.first, separators.second, separators.target)
    | VERB
      | VERB "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | PUNCT "/"
      | VERB "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      | PUNCT "/"
      | NOUN "Z" .obj => model target : ObjectId := ⟨"fixture.z"⟩ => { explanation := "Object." }

#guard ((separators.components.filter (·.text == "/")).map
  (fun word => word.scopeFacets.map (·.description))) == [["A/B/Z"], []]
example : (separators.components.filter (·.text == "/")).map (·.value) =
    [.term UD.DepRel.conj, .term "/"] := rfl

formalized_article reviewedSeparatorExample retained_from .enacted2020 where
  | S reviewedSeparators source 30 "1"
    model operands : (ObjectId × ObjectId × ObjectId) := (reviewedSeparators.first, reviewedSeparators.second, reviewedSeparators.target)
    | VERB
      | VERB "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | PUNCT "/", { explanation := "Same note." }
      | VERB "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      | PUNCT "/", { explanation := "Same note.", value := .term reviewedSeparators.target }
      | NOUN "Z" .obj => model target : ObjectId := ⟨"fixture.z"⟩ => { explanation := "Object." }

#guard ((reviewedSeparators.components.filter (·.text == "/")).map
  (fun word => word.scopeFacets.map (·.description))) == [["A/B/Z"], []]

#guard (reviewedSeparators.components.filter (·.text == "/")).all (·.explanation == "Same note.")

formalized_article overrideSeparatorExample retained_from .enacted2020 where
  | S overriddenSeparators source 130 "1"
    model operands : (ObjectId × ObjectId × ObjectId) := (overriddenSeparators.first, overriddenSeparators.second, overriddenSeparators.target)
    | VERB
      | VERB "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | PUNCT "/", { explanation := "Same note.", value := .term overriddenSeparators.target }
      | VERB "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      | PUNCT "/", { explanation := "Same note.", value := .term overriddenSeparators.target }
      | NOUN "Z" .obj => model target : ObjectId := ⟨"fixture.z"⟩ => { explanation := "Object." }

#guard ((overriddenSeparators.components.filter (·.text == "/")).map
  (fun word => word.scopeFacets.map (·.description))) == [[], []]

#guard (overriddenSeparators.components.filter (·.text == "/")).all (·.explanation == "Same note.")

example : ((overriddenSeparators.components.filter (·.text == "/")).map (·.value)) =
    [.term overriddenSeparators.target, .term overriddenSeparators.target] := rfl

-- Each object phrase contributes its own result to the verb pair.
-- The repeated noun cannot identify either argument by spelling alone.
formalized_article pairOperandsActions retained_from .enacted2020 where
  | S pairOperands source 130 "9"
    | VERB as pairs
      | VERB
        | VERB "take" =>
            model take : ObjectId := ⟨"fixture.take"⟩ => { explanation := "Take." }
        | NOUN
          | ADJ "first" =>
              model left : ObjectId := ⟨"fixture.left"⟩ => { explanation := "Which." }
          | NOUN "item" =>
              model firstItem : ObjectId := ⟨"fixture.a"⟩ => { explanation := "Item." }
          , { formalization := fun node =>
              model objectA := pairOperands.firstItem => node }
      | CCONJ "and", { explanation := "Together.", value := .term pairOperands.pairs }
      | VERB .conj
        | VERB "send" =>
            model send : ObjectId := ⟨"fixture.send"⟩ => { explanation := "Send." }
        | NOUN
          | ADJ "last" =>
              model right : ObjectId := ⟨"fixture.right"⟩ => { explanation := "Which." }
          | NOUN "item" =>
              model lastItem : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Item." }
          , { formalization := fun node =>
              model objectB := pairOperands.lastItem => node }

example : pairOperands.model.Shape := ⟨pairOperands.pairs⟩
#guard pairOperands.pairs == [(pairOperands.take, pairOperands.firstItem), (pairOperands.send, pairOperands.lastItem)]
#guard pairOperands.pairs != [(pairOperands.take, pairOperands.lastItem), (pairOperands.send, pairOperands.firstItem)]

-- A clause group keeps each subject with its own predicate list.
-- Identically spelled actions and the second subject cannot be interchanged.
formalized_article clauseMemberExample retained_from .enacted2020 where
  | S groupMembers source 130 "10"
    | S as routes, { description := "Subject-specific action choices." }
      | S
        | NOUN "A" .nsubj => model actorA : ObjectId := ⟨"fixture.actorA"⟩ => { explanation := "Bound source value." }
        | VERB as firstActions
          | VERB "act" => model actionA : ObjectId := ⟨"fixture.actionA"⟩ => { explanation := "Bound source value." }
          | CCONJ "or"
          | VERB "act" .conj => model actionB : ObjectId := ⟨"fixture.actionB"⟩ => { explanation := "Bound source value." }
      | CCONJ "or"
      | S .conj
        | NOUN "B" .nsubj => model actorB : ObjectId := ⟨"fixture.actorB"⟩ => { explanation := "Bound source value." }
        | VERB "act" => model actionC : ObjectId := ⟨"fixture.actionC"⟩ => { explanation := "Bound source value." }

#guard groupMembers.syntax.subtrees.any fun part =>
  part.value.cat.note.any (·.description == "Subject-specific action choices.")
#guard groupMembers.routes.map (·.predicate) ==
  [some groupMembers.actionA, some groupMembers.actionB, some groupMembers.actionC]
#guard groupMembers.routes.map (·.membersAt? .nsubj) ==
  [some [groupMembers.actorA], some [groupMembers.actorA], some [groupMembers.actorB]]
#guard (groupMembers.routes.map (·.headSource)).eraseDups.length == 3
#guard groupMembers.routes.map (·.membersAt? .nsubj) !=
  [some [groupMembers.actorB], some [groupMembers.actorB], some [groupMembers.actorA]]

-- Different word classes can be local heads of the same logical group.
-- Its membership and the conjuncts supply the condition operands; the
-- object of a verb is not a second condition.
formalized_article mixedConditionExample retained_from .enacted2020 where
  | S mixedConditions source 130 "11"
    model right := NKind.right
    | NOUN .nsubj condition holder
      | NOUN "person" =>
          model holder : ObjectId := ⟨"fixture.holder"⟩ => { explanation := "Holder." }
    | NOUN .any
      | ADJ
        | ADJ "A" =>
            model firstState : ObjectId := ⟨"fixture.state"⟩ => { explanation := "State." }
      | PUNCT ","
      | NOUN .conj
        | NOUN "modifier" .compound =>
            model qualifier : ObjectId := ⟨"fixture.qualifier"⟩ => { explanation := "Nominal qualifier, not a second condition." }
        | NOUN "B" =>
            model otherState : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Other state." }
      | CCONJ "or", { explanation := "Alternatives.", value := .term ConditionGrouping.any }
      | VERB .conj
        | VERB "C" =>
            model action : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Action." }
        | NOUN
          | NOUN "D" =>
              model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target of action only." }

open CnLaw.Organization in
#guard
  let key := mixedConditions.syntax.compileCondition (Facts := Lean.Name → FactStatus)
    (fun k => some (fun reader => reader k))
  key.toOption.any fun condition =>
    condition.inputs.map (·.getString!) == ["holder", "firstState", "otherState", "action"] &&
      condition.evaluate (fun k => if k.getString! == "holder" || k.getString! == "action"
        then .established else .negated) == .established

-- Several unconsumed logical groups within one effect default to all;
-- the outer predicate needs no redundant condition or all marker.
formalized_article implicitScopeExample retained_from .enacted2020 where
  | S scopedAlternatives source 130 "12"
    model rule := NKind.prohibition
    | NOUN .any model people
      | NOUN "A" => model actorA : ObjectId := ⟨"fixture.actorA"⟩ => { explanation := "A." }
      | CCONJ "or", { explanation := "Alternatives.", value := .term ConditionGrouping.any }
      | NOUN "B" .conj => model actorB : ObjectId := ⟨"fixture.actorB"⟩ => { explanation := "B." }
    | VERB
      | VERB "has" => model carrier : ObjectId := ⟨"fixture.carrier"⟩ => { explanation := "Carrier for the two groups, not a fact." }
      | VERB .any model acts
        | VERB "C" => model actC : ObjectId := ⟨"fixture.actC"⟩ => { explanation := "C." }
        | CCONJ "or", { explanation := "Alternatives.", value := .term ConditionGrouping.any }
        | VERB "D" .conj => model actD : ObjectId := ⟨"fixture.actD"⟩ => { explanation := "D." }
      | NOUN .any model objects
        | NOUN "E" => model objectE : ObjectId := ⟨"fixture.objectE"⟩ => { explanation := "E." }
        | CCONJ "or", { explanation := "Alternatives.", value := .term ConditionGrouping.any }
        | NOUN "F" .conj => model objectF : ObjectId := ⟨"fixture.objectF"⟩ => { explanation := "F." }

open CnLaw.Organization in
#guard
  let plan := scopedAlternatives.syntax.compileBoundConditions (Facts := ObjectId → FactStatus)
  plan.toOption.any fun condition =>
    condition.evaluate (fun key => .ofBool (key == scopedAlternatives.actorB ||
      key == scopedAlternatives.actD || key == scopedAlternatives.objectF)) == .established &&
    condition.evaluate (fun key => .ofBool (key == scopedAlternatives.actorB ||
      key == scopedAlternatives.actD)) == .negated &&
    condition.evaluate (fun key =>
      if key == scopedAlternatives.actorB || key == scopedAlternatives.actD then .established
      else if key == scopedAlternatives.objectE || key == scopedAlternatives.objectF then .undetermined
      else .negated) == .undetermined

-- A nested choice and a separate predicate phrase jointly form the
-- premise. The actual independent execution is not a bare carrier.
formalized_article mixedPredicatePremise retained_from .enacted2020 where
  | S routePremise source 130 "13"
    | VERB
      | S .conditional .not
        | S
          | S
            | VERB
              | VERB "approve" => model approveRoute : ObjectId := ⟨"fixture.route.approve"⟩ => { explanation := "First authority." }
              | CCONJ "or" .any
              | VERB "decide" .conj => model decideRoute : ObjectId := ⟨"fixture.route.decide"⟩ => { explanation := "Second authority." }
          | CCONJ "or" .any, { explanation := "The last route is independent." }
          | S .conj
            | VERB "confirm" => model confirmRoute : ObjectId := ⟨"fixture.route.confirm"⟩ => { explanation := "Third authority." }
        | VERB
          | ADP "and", { explanation := "Implementation is a separate requirement." }
          | S
            | VERB "execute" => model executeRoute : ObjectId := ⟨"fixture.route.execute"⟩ => { explanation := "Implementation." }
      | VERB model rule := NKind.prohibition
        | VERB "detain" => model detain : ObjectId := ⟨"fixture.route.detain"⟩ => { explanation := "Prohibited occurrence." }

open CnLaw.Organization in
#guard
  let states := [FactStatus.established,.negated,.undetermined]
  (routePremise.syntax.compileBoundConditions (Facts := ObjectId → FactStatus)).toOption.any fun plan =>
    plan.inputs == [`approveRoute,`decideRoute,`confirmRoute,`executeRoute] &&
    states.all fun a => states.all fun b => states.all fun c => states.all fun execute =>
      plan.evaluate (fun id =>
        if id == routePremise.approveRoute then a
        else if id == routePremise.decideRoute then b
        else if id == routePremise.confirmRoute then c
        else if id == routePremise.executeRoute then execute else .undetermined) ==
        (((a.or b).or c).and execute).not

open CnLaw.Organization in
#guard
  (scopedAlternatives.syntax.compileBoundConditions (Facts := ObjectId → FactStatus)).toOption.any fun plan =>
    plan.inputs == [`actorA,`actorB,`actC,`actD,`objectE,`objectF]

formalized_article implicitCollection retained_from .enacted2020 where
  | S choices source 8 "1"
    | NOUN as alternatives
      | NOUN "A" export_term firstTerm =>
          model a : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | PUNCT "/"
      | NOUN "B" =>
          model b : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      | CCONJ "or" =>
          model anyOf := (fun (xs : List Bool) => xs.any id) => { explanation := "Alternative." }
      | NOUN "C" =>
          model c : ObjectId := ⟨"fixture.c"⟩ => { explanation := "Third." }

#guard choices.alternatives == [choices.a, choices.b, choices.c]

formalized_article reusedCollection retained_from .enacted2020 where
  | S repeated source 9 "1"
    | NOUN as members
      | NOUN "A" =>
          use_term choices.firstTerm as localA => { explanation := "Reused here." }
      | CCONJ "+",
          { explanation := "Together.", value := .term repeated.members }
      | NOUN "B" =>
          model localB : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }

example : repeated.localA = choices.a := rfl
#guard repeated.members == [choices.a, choices.b]
#guard repeated.components.any (fun w => w.text == "A" && w.explanation == "Reused here.")
#guard repeated.components.any (fun w => w.text == "+" && w.explanation == "Together.")
#guard repeated.members != [choices.b, choices.a]

open Lean in
run_cmd do
  -- Quoted identifiers carry macro scopes unlike tags in parsed author input.
  let parsed := fun (line : TSyntax `articleIndentedLine) =>
    line.raw.rewriteBottomUp fun
      | .ident info raw id pre => .ident info raw id.eraseMacroScopes pre
      | other => other
  let optional ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | CCONJ "+"
    | NOUN "B" .conj retained_from .amended2018)
  let projection ← `(articleIndentedLine|
  | NOUN .adjunction (ref := someValue)
    | PART "x")
  let shared ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | CCONJ "+"
    | NOUN "B" .conj
    | NOUN "head")
  let list ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | PUNCT "/"
    | NOUN "B" .conj
    | CCONJ "+"
    | NOUN "C" .conj)
  let detached ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | PUNCT "/"
    | NOUN "B"
    | CCONJ "+"
    | NOUN "C" .conj)
  let mixed ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | CCONJ "&"
    | NOUN "B" .conj
    | CCONJ "+"
    | NOUN "C" .conj)
  let dated ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | CCONJ "+" through .amended2004 => { explanation := "scope" }
    | NOUN "B" .conj through .amended2004 => someValue)
  let changed ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | CCONJ "+" through .amended1999 => { explanation := "scope" }
    | NOUN "B" .conj through .amended2004 => someValue)
  let wrongRole ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | CCONJ "+" through .amended2004 => { explanation := "scope" }
    | NOUN "B" .obj through .amended2004 => someValue)
  -- Logical member detection concerns grammatical positions, not the
  -- source annotation or the edition of a separator.
  let head ← `(articleIndentedLine| | VERB "approve")
  let sibling ← `(articleIndentedLine| | VERB "decide" .conj)
  let wrong ← `(articleIndentedLine| | VERB "decide" .obj)
  let direct ← `(articleIndentedLine| | CCONJ "or" .any)
  let annotated ← `(articleIndentedLine| | CCONJ "or" .any, { explanation := "Alternative." })
  let windowed ← `(articleIndentedLine| | CCONJ "or" .cc through .amended2004)
  let reviewed ← `(articleIndentedLine| | CCONJ "or" .cc through .amended2004 => { explanation := "Alternative." })
  let separator ← `(articleIndentedLine| | PUNCT "," .punct, { explanation := "Boundary." })
  let notSeparator ← `(articleIndentedLine| | NOUN "or" .obj, { explanation := "A real noun." })
  let form := fun (node : TSyntax `articleIndentedLine) => (⟨parsed node⟩ : TSyntax `articleIndentedLine)
  let forms := #[direct,annotated,windowed,reviewed,separator].map form
  unless forms.all (fun middle => coordinationSeparator middle &&
      directMemberSequence #[form head,middle,form sibling] &&
      !directMemberSequence #[form head,middle,form wrong]) &&
      !coordinationSeparator (form notSeparator) &&
      !directMemberSequence #[form head,form notSeparator,form sibling] do
    throwError "a written separator must not change the actual conjunct scope"
  let resolves := fun (line : TSyntax `articleIndentedLine) =>
    match (⟨parsed line⟩ : TSyntax `articleIndentedLine) with
    | `(articleIndentedLine| | $_tag:ident $children:articleIndentedLine*) =>
      let members : Array (TSyntax `articleIndentedLine) := children
      match members with
      | #[_, middle, _] =>
        match middle with
        | `(articleIndentedLine| | $_pos:ident $_text:str $window:articleNodeWindow => $_review:term) =>
          finalCoordinator members 1 (some window)
        | _ => false
      | _ => false
    | _ => false
  unless resolves dated && !resolves changed && !resolves wrongRole do
    throwError "a coordinator must not outlive or guess the window of an optional member"
  unless directGrammarMarker (parsed list) `CCONJ && !directGrammarMarker (parsed detached) `CCONJ &&
      !directGrammarMarker (parsed mixed) `CCONJ do
    throwError "only a single explicit group can inherit its coordinator"
  if directGrammarMarker (parsed shared) `CCONJ || directGrammarMarker (parsed optional) `CCONJ || directGrammarMarker (parsed projection) `PART then
    throwError "a dated alternative or an explicit projection cannot supply an implicit link"

-- A later typed use within the same sentence depends on the exporting
-- node, even if only the consumer is a public field.
formalized_article sameSentence retained_from .enacted2020 where
  | S linked source 10 "1"
    | NOUN "Widget" export_term sourceTerm =>
        model origin : ObjectId := ⟨"fixture.origin"⟩ => { explanation := "Original." }
    | VERB "uses"
    | NOUN "Widget" =>
        use_term linked.sourceTerm as copyOfA => { explanation := "Reused." }

example : linked.model.expected.copyOfA = linked.origin := rfl
example : linked.copyOfA = linked.sourceTerm.exportedModel.value := rfl

/-- error: cyclic dependency between typed sentence nodes -/
#guard_msgs in
formalized_article cyclicSentence retained_from .enacted2020 where
  | S cyclicReuse source 10 "1"
    | NOUN "Widget" export_term sourceTerm =>
        model origin : ObjectId := cyclicReuse.copyOfA => { explanation := "Original." }
    | VERB "uses"
    | NOUN "Widget" =>
        use_term cyclicReuse.sourceTerm as copyOfA => { explanation := "Reused." }

-- A modifier can read its following head without exporting either one.
formalized_article internalOrder retained_from .enacted2020 where
  | S forwardRead source 130 "1"
    model action : ObjectId := ⟨"fixture.act"⟩
    | NOUN "modifier" =>
        model modifier := forwardRead.head => { explanation := "Uses the following head." }
    | NOUN "head" =>
        model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Head." }
    | VERB "acts", { explanation := "Action.", value := .term forwardRead.action }

example : forwardRead.model.Shape := ⟨forwardRead.action⟩
example : forwardRead.modifier = forwardRead.head := rfl
#guard (ClauseTree.components forwardRead.syntax).map (·.text) == ["modifier", "head", "acts"]

/-- error: cyclic dependency between typed sentence nodes -/
#guard_msgs in
formalized_article internalCycle retained_from .enacted2020 where
  | S cyclicRead source 130 "2"
    model action : ObjectId := ⟨"fixture.act"⟩
    | NOUN "modifier" =>
        model modifier := cyclicRead.head => { explanation := "Uses the following head." }
    | NOUN "head" =>
        model head : ObjectId := cyclicRead.modifier => { explanation := "Cycle." }
    | VERB "acts", { explanation := "Action.", value := .term cyclicRead.action }

formalized_article dependentAlias retained_from .enacted2020 where
  | S dependentExample source 130 "7"
    model action : ObjectId := ⟨"fixture.act"⟩
    | NOUN export_term groupTerm
      | NOUN "head" =>
          model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Head." }
      | NOUN "other" =>
          model other : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Same value." }
      , { formalization := fun node =>
          model owner := dependentExample.head =>
          model lookup : (ObjectId → Option ObjectId) :=
            (fun key => if key == dependentExample.other then some owner else none) => node }
    | VERB "acts", { explanation := "Action.", value := .term dependentExample.action }

example : dependentExample.groupTerm.exportedModel.value = dependentExample.lookup := rfl
example : dependentExample.model.Shape := ⟨dependentExample.action⟩

-- The exported model must also survive the equivalent local binding.
formalized_article lookupViaLetExample retained_from .enacted2020 where
  | S lookupViaLet source 130 "7"
    model action : ObjectId := ⟨"fixture.act"⟩
    | NOUN export_term groupTerm
      | NOUN "head" =>
          model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Head." }
      | NOUN "other" =>
          model other : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Same value." }
      , { formalization := fun node =>
          model owner := lookupViaLet.head =>
          model lookup : (ObjectId → Option ObjectId) :=
            (let read := fun (key : ObjectId) => if key == lookupViaLet.other then some owner else none
             read) => node }
    | VERB "acts", { explanation := "Action.", value := .term lookupViaLet.action }

example : lookupViaLet.groupTerm.exportedModel.value = lookupViaLet.lookup := rfl
example : lookupViaLet.model.Shape := ⟨lookupViaLet.action⟩

/-- error: the exported evaluator must use the input from its own phrase -/
#guard_msgs in
formalized_article shadowedAlias retained_from .enacted2020 where
  | S shadowedExample source 130 "8"
    model action : ObjectId := ⟨"fixture.act"⟩
    | NOUN export_term groupTerm
      | NOUN "head" =>
          model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Head." }
      | NOUN "other" =>
          model other : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Same value." }
      , { formalization := fun node =>
          model owner := shadowedExample.head =>
          model lookup : (ObjectId → Option ObjectId) :=
            (fun owner => if owner == shadowedExample.other then some owner else none) => node }
    | VERB "acts", { explanation := "Action.", value := .term shadowedExample.action }

-- Only the local identity described by the attribution is eligible. Equal
-- identifiers do not make a second node interchangeable with that identity.
formalized_article ownedAttribute retained_from .enacted2020 where
  | S attributeExample source 130 "5"
    model action : ObjectId := ⟨"fixture.act"⟩
    | NOUN export_term groupTerm
      | NOUN "head" =>
          model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Head." }
      | NOUN "other" =>
          model other : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Same value." }
      , { formalization := fun node =>
          model owner := attributeExample.head =>
          model description : (PropertyAttribution ObjectId ObjectId) :=
            ⟨owner, attributeExample.other⟩ => node }
    | VERB "acts", { explanation := "Action.", value := .term attributeExample.action }

example : attributeExample.groupTerm.exportedModel.value = attributeExample.description := rfl
example : attributeExample.model.Shape := ⟨attributeExample.action⟩

/-- error: the attribution must describe the identity of its own phrase -/
#guard_msgs in
formalized_article wrongAttribute retained_from .enacted2020 where
  | S switchedSubject source 130 "6"
    model action : ObjectId := ⟨"fixture.act"⟩
    | NOUN export_term groupTerm
      | NOUN "head" =>
          model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Head." }
      | NOUN "other" =>
          model other : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Same value." }
      , { formalization := fun node =>
          model owner := switchedSubject.head =>
          model description : (PropertyAttribution ObjectId ObjectId) :=
            ⟨switchedSubject.other, owner⟩ => node }
    | VERB "acts", { explanation := "Action.", value := .term switchedSubject.action }

-- Independent rule results survive together. Their common input and
-- the helper rule used to construct a result stay local to this tree.
open CnLaw.Organization in
formalized_article linkedRules retained_from .enacted2020 where
  | S coordinatedRules source 130 "7"
    | VERB
      | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First object." }
      | VERB "applies" => model active : Bool := true => { explanation := "Scope." }
      , { formalization := fun node =>
          model baseRule := (ruleFor coordinatedRules.first
            (fun fact => FactStatus.and fact (FactStatus.ofBool coordinatedRules.active))) =>
          model firstRule := (ruleFor coordinatedRules.baseRule.effect coordinatedRules.baseRule.applies
            (some fun fact => fact.not)) => node }
    | VERB .conj
      | NOUN "B" => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second object." }
      | VERB "applies" => model other : Bool := false => { explanation := "Independent scope." }
      , { formalization := fun node =>
          model secondRule := (ruleFor coordinatedRules.second
            (fun fact => FactStatus.and fact (FactStatus.ofBool coordinatedRules.other))) => node }

example : coordinatedRules.model.Shape := ⟨coordinatedRules.firstRule, coordinatedRules.secondRule⟩
#guard coordinatedRules.model.expected.firstRule.effect == coordinatedRules.first &&
  coordinatedRules.model.expected.secondRule.effect == coordinatedRules.second &&
  coordinatedRules.model.expected.firstRule.activeStatus .established == .established &&
  coordinatedRules.model.expected.secondRule.activeStatus .established == .negated

-- A public query consumes one rule through a helper. A second rule on a
-- different node is an independent result, even with the same type.
formalized_article mixedResults retained_from .enacted2020 where
  | S mixedRules source 130 "8"
    | VERB model answer : ObjectId := mixedRules.intermediate
      | NOUN "A" => model left : ObjectId := ⟨"fixture.left"⟩ => { explanation := "First." }
      , { formalization := fun node =>
          model intermediate := (ruleFor mixedRules.left).effect => node }
    | VERB .conj
      | NOUN "B" => model right : ObjectId := ⟨"fixture.right"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model independent := (ruleFor mixedRules.right) => node }

example : mixedRules.model.Shape := ⟨mixedRules.answer, mixedRules.independent⟩
#guard mixedRules.model.expected.answer == mixedRules.left &&
  mixedRules.model.expected.independent.effect == mixedRules.right

-- The time parameter of a private dependency is consumed locally.
-- It must not make the whole sentence take an extra parameter.
formalized_article privateTimeInput retained_from .enacted2020 where
  | S timeInput source 130 "8"
    | VERB model answer : ObjectId := (timeInput.intermediate Nat)
      | NOUN "A" => model left : ObjectId := ⟨"fixture.left"⟩ => { explanation := "First." }
      , { formalization := fun node =>
          model intermediate : (Type → ObjectId) := (fun _ => (ruleFor timeInput.left).effect) => node }
    | VERB .conj
      | NOUN "B" => model right : ObjectId := ⟨"fixture.right"⟩ => { explanation := "Second." }
      , { formalization := fun node =>
          model independent := (ruleFor timeInput.right) => node }

example : timeInput.model.Shape := ⟨timeInput.answer, timeInput.independent⟩
#guard timeInput.model.expected.answer == timeInput.left &&
  timeInput.model.expected.independent.effect == timeInput.right

-- The modifier reads a phrase, the phrase reads its own child. Neither is
-- a public result. The ordered output still reflects the original leaves.
formalized_article privatePhraseOrder retained_from .enacted2020 where
  | S forwardPhrase source 130 "3"
    model action : ObjectId := ⟨"fixture.act"⟩
    | PART "modifier" =>
        model modifier := forwardPhrase.groupValue => { explanation := "Refers to the whole phrase." }
    | NOUN
      | NOUN "head" =>
          model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Head." }
      , { formalization := fun node =>
          model groupValue := forwardPhrase.head => node }
    | VERB "acts", { explanation := "Action.", value := .term forwardPhrase.action }

example : forwardPhrase.model.Shape := ⟨forwardPhrase.action⟩
example : forwardPhrase.modifier = forwardPhrase.head := rfl
#guard (ClauseTree.components forwardPhrase.syntax).map (·.text) == ["modifier", "head", "acts"]

/-- error: cyclic dependency between typed sentence nodes -/
#guard_msgs in
formalized_article privatePhraseCycle retained_from .enacted2020 where
  | S backwardPhrase source 130 "4"
    model action : ObjectId := ⟨"fixture.act"⟩
    | PART "modifier" =>
        model modifier := backwardPhrase.groupValue => { explanation := "Refers to the whole phrase." }
    | NOUN
      | NOUN "head" =>
          model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Head." }
      , { formalization := fun node =>
          model groupValue := backwardPhrase.modifier => node }
    | VERB "acts", { explanation := "Action.", value := .term backwardPhrase.action }

-- Equal object identifiers and identical source words do not establish a shared
-- registration. Only direct aliases of the source-bound owner inherit it.
formalized_article registeredObjects retained_from .enacted2020 where
  | S namedObjects source 131 "1"
    model organizations : (ObjectId × ObjectId) := (namedObjects.authority, namedObjects.place)
    | PROPN "Alpha" export_term organTerm =>
        model authority : ObjectId := (CnLaw.Organization.named ⟨"fixture.alpha"⟩) =>
          { explanation := "Named organization." }
    | PROPN "Alpha" export_term placeTerm =>
        model place : ObjectId := ⟨"fixture.alpha"⟩ =>
          { explanation := "Plain reference." }
    | PUNCT "."

#guard namedObjects.authority == namedObjects.place
#guard namedObjects.authority.organizationNames.sourceTermsPresent
#guard namedObjects.termEntries.get.any (fun row =>
  row.term == namedObjects.organTerm && row.organizationKey == some "fixture.alpha")
#guard namedObjects.termEntries.get.any (fun row =>
  row.term == namedObjects.placeTerm && row.organizationKey.isNone)

-- A private typed view defines the exported reference independently of
-- the Boolean result. The source identity remains directly readable.
formalized_article referencedOrganization retained_from .enacted2020 where
  | S typedOwner source 135 "1"
    | NOUN as members
      | NOUN "A" => model first : ObjectId := ⟨"a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj => model second : ObjectId := ⟨"b"⟩ => { explanation := "Second." }
    | VERB model known : Bool := (typedOwner.actor != CnLaw.Objects.ObjectRef.unidentified)
      | PROPN "Z" export_term actorTerm =>
          model owner : ObjectId := (CnLaw.Organization.named ⟨"fixture.z"⟩) =>
            { explanation := "Actor." }
      | VERB "X" => model act : ObjectId := ⟨"x"⟩ => { explanation := "Act." }
      , { formalization := fun node =>
          model actor : CnLaw.Objects.ObjectRef := (.object typedOwner.owner) => node }

example : typedOwner.model.Shape := ⟨typedOwner.members, typedOwner.known⟩
example : typedOwner.actorTerm.exportedModel.value = ObjectRef.object typedOwner.owner := rfl

private def directOwner := namedObjects.authority
private def computedOwner (b : Bool) := if b then namedObjects.authority else namedObjects.place
private def computedIdentity := computedOwner true
run_cmd do
  let env ← Lean.getEnv
  let lookup := CnLaw.Organization.registeredName? env
  unless lookup ``directOwner == some (``namedObjects.authority.organizationId, "Alpha") &&
      (lookup ``namedObjects.place).isNone && (lookup ``computedIdentity).isNone do
    throwError "organization provenance did not follow exactly the named definition"


-- An authored clausal subject uses the same rule generation path as a
-- qualified nominal subject. No explicit subject-to-rule forwarding is needed.
formalized_article governedClausalSubject retained_from .enacted2020 where
  | S clausalDuty source 58 "1"
    | S .csubj condition
      | VERB "A" => model premise : ObjectId := ⟨"fixture.premise"⟩ => { explanation := "Premise." }
    | VERB model effect := CnLaw.NKind.duty
      | VERB "X" => model act : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Action." }
      | NOUN condition
        | NOUN "B" => model eligible : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Recipient." }

open CnLaw.Organization in
#guard
  let states := [FactStatus.established, .negated, .undetermined]
  states.all fun a => states.all fun b =>
    let observe := fun key => if key == clausalDuty.premise then a else .undetermined
    clausalDuty.effect.activeStatus (.established, observe, b) == a.and b


-- A named evidence operand remains in the source, outside the exported
-- sentence record. Fixing the output interface does not suppress conditions.
formalized_article sourceOnlyCondition retained_from .enacted2020 where
  | S privateEvidence source 58 "1"
    model action : ObjectId := ⟨"fixture.x"⟩
    | NOUN condition
      | NOUN "A" => model premise : ObjectId := ⟨"fixture.premise"⟩ => { explanation := "Evidence." }
    | VERB "X", { explanation := "Result.", value := .term privateEvidence.action }
    | NOUN "B"

example : privateEvidence.model.Shape := ⟨privateEvidence.action⟩
open CnLaw.Organization in
#guard
  (privateEvidence.syntax.fieldOccurrence? ``privateEvidence.premise).isSome &&
  (privateEvidence.syntax.compileBoundConditions (.single `premise (id : FactStatus → FactStatus))).toOption.any
    (fun plan => plan.evaluate .undetermined == .undetermined)

-- A focal model automatically consumes its supporting conditional clause.
-- The link itself establishes a single typed premise; no condition marker,
-- manual rule function or occurrence list is needed.
formalized_article linkedAuthorFixture retained_from .enacted2020 where
  | S linkedAuthor source 131 "1"
    | VERB
      | S .conditional
        | VERB
          | VERB "A" =>
              model ready : ObjectId := ⟨"fixture.ready"⟩ => { explanation := "Condition." }
      | VERB model rule := NKind.duty
        | VERB "B" =>
            model action : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Action." }

open CnLaw.Organization in
#guard [FactStatus.established, .negated, .undetermined].all fun status =>
  linkedAuthor.rule.activeStatus (.established, fun observed =>
    if observed.object == linkedAuthor.ready then status else .undetermined) == status
#guard linkedAuthor.rule.effect == (.duty, linkedAuthor.action)

-- Equal action identities in different linked clauses keep their actual
-- grammatical subjects; the generated rule consumes those bindings.
formalized_article linkedActorFixture retained_from .enacted2020 where
  | S linkedActors source 131 "2"
    | VERB
      | S .conditional
        | S
          | PROPN "A" .nsubj =>
              model actorA : ObjectRef := (.object ⟨"fixture.A"⟩) => { explanation := "First actor." }
          | VERB "acts" =>
              model actA : ObjectId := ⟨"fixture.sharedAction"⟩ => { explanation := "First action." }
        | CCONJ "or" .any
        | S .conj
          | PROPN "B" .nsubj =>
              model actorB : ObjectRef := (.object ⟨"fixture.B"⟩) => { explanation := "Second actor." }
          | VERB "acts" =>
              model actB : ObjectId := ⟨"fixture.sharedAction"⟩ => { explanation := "Second action." }
      | VERB model rule := NKind.duty
        | VERB "C" =>
            model action : ObjectId := ⟨"fixture.focalAction"⟩ => { explanation := "Focal action." }

open CnLaw.Organization in
#guard linkedActors.rule.activeStatus (.established, fun observed =>
  if observed.object == linkedActors.actB &&
      observed.arguments.contains (.nsubj, some linkedActors.actorB) then
    .established else .undetermined) == .established

open CnLaw.Organization in
#guard
  let field : LegalModel.ClauseField linkedActors.model.Shape
      (RulePair.Rule (FactStatus × (BoundCondition → FactStatus)) (NKind × ObjectId) FactStatus) :=
    ⟨``linkedActors.rule, (·.rule)⟩
  let reader : BoundCondition → FactStatus := fun observed =>
    if observed.object == linkedActors.actB &&
        observed.arguments.contains (.nsubj, some linkedActors.actorB) then
      .established else .undetermined
  (linkedActors.syntax.queryRule linkedActors.model field .established reader
    (agreement := none)).toOption.any fun answer =>
      answer.status == .established && answer.candidate.expected == (.duty, linkedActors.action) &&
      answer.observations.map Prod.snd == [.undetermined, .established] &&
      (answer.conditions? linkedActors.model linkedActors.syntax).isSome

/-- error: condition premise needs one predicate or an explicit grouping -/
#guard_msgs in
formalized_article ambiguousLinkedAuthor retained_from .enacted2020 where
  | S invalidLinked source 131 "3"
    | VERB
      | S .conditional
        | VERB "A" => model a : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
        | VERB "B" => model b : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      | VERB model rule := NKind.duty
        | VERB "C" => model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Target." }

-- The existing as type annotation projects actual direct members to a common Lean type.
formalized_article typedCoordinationFixture retained_from .enacted2020 where
  | S typedGroup source 132 "1"
    | NOUN as members : Int
      | NOUN "A" => model first : Nat := 1 => { explanation := "First." }
      | CCONJ "and"
      | NOUN "B" .conj => model second : Int := (2 : Int) => { explanation := "Second." }
#guard typedGroup.members == ([1, 2] : List Int)

-- The explicitly classified action type interprets a typed attributed object
-- and a direct recipient in one coordinated list, without manual pairing.
formalized_article qualifiedActionFixture retained_from .enacted2020 where
  | S qualifiedActions source 133 "1"
    | VERB as actions : Observation.ClassifiedAction
      | VERB
        | VERB "protect" =>
            model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Action." }
        | NOUN model benefit := PropertyAttribution.mk
          | NOUN .adjunction
            | NOUN "recipient" =>
                model recipient : ObjectId := ⟨"fixture.recipient"⟩ => { explanation := "Recipient." }
            | PART "of", { explanation := "Relation.", value := .fromSyntax }
          | NOUN "life" =>
              model life : ObjectId := ⟨"fixture.life"⟩ => { explanation := "Detail." }
      | CCONJ "and"
      | VERB .conj
        | VERB "help" =>
            model help : ObjectId := ⟨"fixture.help"⟩ => { explanation := "Action." }
        | NOUN "family" =>
            model family : ObjectId := ⟨"fixture.family"⟩ => { explanation := "Recipient." }
#guard qualifiedActions.actions ==
  [⟨qualifiedActions.protect, qualifiedActions.recipient, some qualifiedActions.life⟩,
   ⟨qualifiedActions.help, qualifiedActions.family, none⟩]

-- Membership, a provision-qualified scope, and alternatives are read
-- from one actual condition plan. The case supplies no names or slots.
formalized_article scopedPredicateFixture retained_from .enacted2020 where
  | S scopedPermission source 134 "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Authority." }
    | VERB
      | VERB "permit" => model modality : CnLaw.NKind := .permission => { explanation := "Permission." }
      | S .ccomp model rule := scopedPermission.modality
        | NOUN .nsubj condition member
          | NOUN "members" => model member : ObjectId := ⟨"fixture.member"⟩ => { explanation := "Subject." }
        | VERB
          | ADP .adjunction .advmod condition scope
            | ADP "within", { explanation := "Scope.", value := .fromSyntax }
            | NOUN
              | NOUN .adjunction .nmod
                | NOUN "law" .nmod => model law : ObjectId := ⟨"fixture.law"⟩ => { explanation := "Instrument." }
                | NOUN "provision" => model provision : ObjectId := ⟨"fixture.provision"⟩ => { explanation := "Provision." }
              | NOUN "scope" => model scope : ObjectId := ⟨"fixture.scope"⟩ => { explanation := "Scope." }
          | VERB .any
            | VERB "first" => model first : ObjectId := ⟨"fixture.first"⟩ => { explanation := "First." }
            | CCONJ "or", { explanation := "Alternatives.", value := .fromSyntax }
            | VERB "second" .conj => model second : ObjectId := ⟨"fixture.second"⟩ => { explanation := "Second." }

open CnLaw.Organization in
#guard (let field := clause_field scopedPermission.model.Shape.rule
  let facts : ScopedPredicateEvidence :=
    ⟨fun obj => if obj == scopedPermission.member then .established else .negated,
     fun law provision scope => if law == scopedPermission.law &&
       provision == scopedPermission.provision && scope == scopedPermission.scope then .established else .negated,
     fun obj => if obj == scopedPermission.second then .established else .negated⟩
  let tree := scopedPermission.syntax
  let wrong : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.objectBinding.any (·.1 == ``scopedPermission.law) then node.withDependency .obj else node
  (tree.queryRule scopedPermission.model field .established facts (agreement := none)).toOption.any
    (·.status == .established) &&
    (wrong.queryRule scopedPermission.model field .established facts (agreement := none)).toOption.isNone &&
    (tree.queryRule scopedPermission.model field .established
      { facts with provision := fun _ _ _ => .undetermined }
      (agreement := none)).toOption.any (·.status == .undetermined))


-- The generated query itself resolves the governing party of a content
-- clause. A changed attachment is a source error, not a missing case fact.
open CnLaw.Organization in
#guard
  let query := scopedPermission.rule.query
  let facts : ScopedPredicateEvidence := ⟨fun _ => .established, fun _ _ _ => .established, fun _ => .established⟩
  let moved : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``scopedPermission.rule then node.withDependency .acl else node
  (query.evaluate (⟨.established, scopedPermission.authority, facts⟩ : ScopedAuthorityCase)).toOption.map (·.status) == some .established &&
  (query.evaluate (⟨.established, scopedPermission.member, facts⟩ : ScopedAuthorityCase)).toOption.map (·.status) == some .negated &&
  (query.evaluate (⟨.established, facts⟩ : RuleCase ScopedPredicateEvidence)).toOption.map (·.status) == some .established &&
  (match ({ query with originCertificate := none, tree := moved }).evaluate (⟨.established, scopedPermission.authority, facts⟩ : ScopedAuthorityCase) with
   | .error .invalidScope => true
   | _ => false)

-- The author-facing fixed source query also certifies its bindings
-- during elaboration, before a case can be supplied.
open CnLaw.Organization in
#guard (ClauseTree.scopedPredicateQuery scopedPermission.syntax scopedPermission.model
  (clause_field scopedPermission.model.Shape.rule) scopedPermission.authority)
  scopedPermission.authority .established (fun _ => .established) (fun _ _ _ => .established)
  (fun _ => .established) == .established

example : True := by
  let tree := scopedPermission.syntax
  let wrong : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.objectBinding.any (·.1 == ``scopedPermission.law) then node.withDependency .obj else node
  fail_if_success
    have := ClauseTree.scopedPredicateQuery wrong scopedPermission.model
      (clause_field scopedPermission.model.Shape.rule) scopedPermission.authority
  trivial


end CnLaw.AuthorMinimalArticle

namespace CnLaw.MovingCitation
open CnLaw.Syntax CnLaw.Objects

edition_family for registered "fixture-moving-citation" titled "Moving citation" where
  enacted ("2020-01-01", 20200101)
  amended ("2021-01-01", 20210101)

formalized_article movingExample retained_from .enacted2020 source 51 where
  | S subjectItem source "2" retained_from .enacted2020 through .enacted2020
      source "1" retained_from .amended2021
    | NOUN "X" => model item : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Object." }
  | S referringItem source "3"
    | NOUN "Y" => model direct := subjectItem.item => { explanation := "Same object." }

-- A generated rule in a fixed later source cannot be queried under a
-- version in which the sentence had not yet come into force.
formalized_article editionRuleFixture retained_from .amended2021 where
  | S laterRule source 92 "1" model rule := laterRule.kind
    | NOUN condition eligibility
      | NOUN "eligible" => model eligibility : ObjectId := ⟨"fixture.eligible"⟩ => { explanation := "Eligibility." }
    | VERB
      | AUX "must" => model kind : NKind := .duty => { explanation := "Effect." }
      | VERB "act"

#guard (laterRule.eligibility.queryAt .enacted2020).isNone
#guard (laterRule.eligibility.queryAt .amended2021).any fun query =>
  (query.evaluate SourceNodeCase.selected).toOption.any fun result =>
    result.model.expected == laterRule.eligibility && result.quotation == "eligible"
#guard
  let query := laterRule.eligibility.query
  let wrong := query.tree.fold fun label children =>
    let label := match label with
      | .terminal category word => .terminal { category with fields := category.fields.erase query.name } word
      | other => other
    (RoseTree.node label children : ClauseTree CnLaw.LegalModel.ReviewTypeBinding)
  match ({ query with originCertificate := none, tree := wrong }).evaluate SourceNodeCase.selected with
  | .error .missingRoot => true
  | _ => false
#guard (laterRule.rule.queryAt .enacted2020).isNone
#guard (laterRule.rule.queryAt .amended2021).any fun query =>
  (query.evaluate (⟨.established,
    fun object => if object == laterRule.eligibility then Organization.FactStatus.established else .negated⟩ :
      RuleCase (ObjectId → Organization.FactStatus))).toOption.any fun result =>
    result.status == .established &&
    result.candidate.reading.source.provision.edition == "2021-01-01"

-- Even the same printed tokens cannot substitute a different attachment.
#guard
  match laterRule.queryAt .amended2021 with
  | some sentence =>
    let wrong := sentence.tree.fold fun label children =>
      let tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
      if label.cat.conditionInput.isSome then tree.withDependency .obj else tree
    (laterRule.rule.query.fixedNodeIn? { sentence with originCertificate := none, tree := wrong }).isNone
  | none => false

-- An ordinary syntactic frame is bound by grammatical role, not token order.
-- The same type-directed composition applies to fixed and retained source.
formalized_article roleFrameFixture retained_from .enacted2020 where
  | S reorderedFrame source 55 "1"
    | S as frame
      | NOUN "target" .obj => model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }
      | NOUN "agent" .nsubj => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Subject." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Predicate." }

#guard (reorderedFrame.frame.subjectBinding?.bind (·.value)) == some reorderedFrame.agent &&
  reorderedFrame.frame.predicate == some reorderedFrame.act &&
  reorderedFrame.frame.membersAt? .obj == some [reorderedFrame.target]

formalized_article retainedRoleFrameFixture retained_from .enacted2020 source 56 where
  | S retainedFrame source "1" retained_from .enacted2020 through .enacted2020
      source "2" retained_from .amended2021
      ({ conclusion := "One role-bound predicate.", scopeNote := "Retain the source roles.",
         value := some frame })
    | S as frame
      | NOUN "target" .obj => model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Predicate." }
      | NOUN "agent" .nsubj => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Subject." }

#guard [.enacted2020, .amended2021].all fun edition =>
  (retainedFrame.modelAt edition).any fun result =>
    (result.expected.subjectBinding?.bind (·.value)) == some ⟨"fixture.agent"⟩ &&
    result.expected.predicate == some ⟨"fixture.act"⟩ &&
    result.expected.membersAt? .obj == some [⟨"fixture.target"⟩]

#guard ((retainedFrame.retainedSyntax .amended2021).join).any fun selected =>
  let wrongTarget := selected.fold fun label children =>
    let tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .obj then tree.withDependency .nsubj else tree
  (retainedFrame.retainedSource.evaluate .amended2021 selected).isSome &&
    (retainedFrame.retainedSource.evaluate .amended2021 wrongTarget).isNone


-- A purely syntactic copula is not a semantic operand. A nominal
-- predication takes its marked subject and head in role order.
formalized_article copulaRoleFixture retained_from .enacted2020 where
  | S copularSource source 57 "1"
    | S model property := PropertyAttribution.mk
      | NOUN "property" => model propertyValue : ObjectId := ⟨"fixture.property"⟩ => { explanation := "Predication." }
      | AUX "is" .cop, { explanation := "Copula.", value := .fromSyntax }
      | NOUN "subject" .nsubj => model subjectValue : ObjectId := ⟨"fixture.subject"⟩ => { explanation := "Subject." }

#guard copularSource.property.subject == copularSource.subjectValue &&
  copularSource.property.property == copularSource.propertyValue


-- A governing verbal head stays the action of a normative model even
-- when its complement is the initial source constituent.
formalized_article complementRuleFixture retained_from .enacted2020 where
  | S complementRule source 60 "1"
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Actor." }
    | VERB model rule := CnLaw.NKind.duty
      | VERB "content" .xcomp => model content : ObjectId := ⟨"fixture.content"⟩ => { explanation := "Content." }
      | VERB "govern" => model governor : ObjectId := ⟨"fixture.governor"⟩ => { explanation := "Governing action." }

#guard complementRule.rule.effect == (.duty, complementRule.governor, complementRule.content)
#guard complementRule.rule.activeStatus (.established, complementRule.actor) == .established


-- The same direct role resolver handles a nominal head/modifier and
-- the content of a governing predicate. The outer window is selected
-- independently of the stable contents of the qualified constituent.
formalized_article complementFixture retained_from .enacted2020 where
  | S qualifiedContent source 58 "1"
      ({ conclusion := "One predicate and its content.", scopeNote := "No asserted performance.",
         value := some qualification })
    | VERB model qualification := PropertyAttribution.mk
      | VERB "require" => model requirement : ObjectId := ⟨"fixture.need"⟩ => { explanation := "Requirement." }
      | VERB "act" .xcomp => model action : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Content." }

#guard [.enacted2020, .amended2021].all fun edition =>
  (qualifiedContent.modelAt edition).any fun result =>
    result.expected.subject == ⟨"fixture.act"⟩ &&
    result.expected.property == ⟨"fixture.need"⟩

formalized_article nominalModifierFixture retained_from .enacted2020 where
  | S qualifiedNominal source 59 "1"
      ({ conclusion := "A retained qualification.", scopeNote := "Only the active phrase.",
         value := some qualified })
    | NOUN "anchor"
    | NOUN retained_from .amended2021
      | PART "also"
      | NOUN model qualified := PropertyAttribution.mk
        | ADJ "qualified" .amod => model propertyValue : ObjectId := ⟨"fixture.property"⟩ => { explanation := "Modifier." }
        | NOUN "object" => model subjectValue : ObjectId := ⟨"fixture.object"⟩ => { explanation := "Head." }

#guard (qualifiedNominal.modelAt .enacted2020).any (·.expected.isNone)
#guard (qualifiedNominal.modelAt .amended2021).any fun result =>
  result.expected.any fun item => item.subject == ⟨"fixture.object"⟩ &&
    item.property == ⟨"fixture.property"⟩


-- A term export is metadata on a real modeled phrase. The containing
-- nominal qualification reads that phrase as one typed operand.
formalized_article composedExportFixture retained_from .enacted2020 where
  | S composedExport source 61 "1"
    | NOUN model full := PropertyAttribution.mk
      | NOUN .adjunction .nmod
        | NOUN "owner" => model owner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
        | PART "of", { explanation := "Grammatical relation.", value := .fromSyntax }
      | NOUN export_term qualifiedAsset model asset := PropertyAttribution.mk
        | ADJ "qualified" .amod => model qualification : ObjectId := ⟨"fixture.qualification"⟩ => { explanation := "Modifier." }
        | NOUN "asset" => model head : ObjectId := ⟨"fixture.asset"⟩ => { explanation := "Head." }

#guard composedExport.full.subject.subject == composedExport.head &&
  composedExport.full.subject.property == composedExport.qualification &&
  composedExport.full.property == composedExport.owner
#guard composedExport.termEntries.get.any (fun row =>
  row.declaresTerm && row.spelling == "qualifiedasset")
#guard composedExport.qualifiedAsset.exportedModel.value == composedExport.asset


-- A versioned parent consumes its directly derived child model, not
-- a second flat set of the child's lexical anchors.
formalized_article nestedRetainedFixture retained_from .enacted2020 where
  | S nestedRetained source 62 "1"
      ({ conclusion := "Nested qualified group.", scopeNote := "Only when this group is present.",
         value := some group })
    | NOUN "anchor"
    | NOUN retained_from .amended2021 model group := PropertyAttribution.mk
      | NOUN .adjunction .nmod
        | NOUN "organization" => model organization : ObjectId := ⟨"fixture.organization"⟩ => { explanation := "Organization." }
        | PART "of", { explanation := "Grammatical relation.", value := .fromSyntax }
      | NOUN model quantified := PropertyAttribution.mk
        | DET "all" .det => model scope : CnLaw.LegalModel.ScopeQuantifier := .universal => { explanation := "Quantifier." }
        | NOUN "workers" => model workers : ObjectId := ⟨"fixture.workers"⟩ => { explanation := "Workers." }

#guard (nestedRetained.modelAt .enacted2020).any (·.expected.isNone)
#guard (nestedRetained.modelAt .amended2021).any fun result =>
  result.expected.any fun group =>
    group.property == ⟨"fixture.organization"⟩ &&
    group.subject.subject == ⟨"fixture.workers"⟩ &&
    group.subject.property == .universal

#guard ((nestedRetained.retainedSyntax .amended2021).join).any fun selected =>
  let wrong := selected.fold fun label children =>
    let tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.anchor.any (·.slot == `scope) then tree.withDependency .obj else tree
  (nestedRetained.retainedSource.evaluate .amended2021 selected).isSome &&
    (nestedRetained.retainedSource.evaluate .amended2021 wrong).isNone


-- A lexical node inherits its enclosing source window. It needs no
-- separately named phrase alias simply to become optional across editions.
formalized_article inheritedLeafWindowFixture retained_from .enacted2020 where
  | S inheritedLeafWindow source 63 "1"
      ({ conclusion := "A selected lexical reference.", scopeNote := "Use the enclosing source window.",
         value := some (oldName, newName) })
    | NOUN through .enacted2020
      | NOUN "old" => model oldName : ObjectId := ⟨"fixture.old"⟩ => { explanation := "Earlier." }
      | PART "of"
    | NOUN retained_from .amended2021
      | NOUN "new" => model newName : ObjectId := ⟨"fixture.new"⟩ => { explanation := "Later." }
      | PART "of"

#guard (inheritedLeafWindow.modelAt .enacted2020).any fun result =>
  result.expected == (some ⟨"fixture.old"⟩, none)
#guard (inheritedLeafWindow.modelAt .amended2021).any fun result =>
  result.expected == (none, some ⟨"fixture.new"⟩)


-- The unnamed coordination supplies the same model operand across editions.
-- Only the members actually present in the edition's tree are read.
formalized_article changingMembers retained_from .enacted2020 where
  | S qualitiesFor source 52 "1"
      ({ conclusion := "Edition-local properties.", scopeNote := "Read the active members.",
         value := some description })
    | NOUN model description := PropertyAttribution.mk
      | NOUN "A" => model owner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
      | NOUN
        | ADJ "X" => model x : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Property." }
        | ADJ "Y" .conj => model y : ObjectId := ⟨"fixture.y"⟩ => { explanation := "Property." }
        | ADJ "Z" .conj retained_from .amended2021 =>
            model z : ObjectId := ⟨"fixture.z"⟩ => { explanation := "New property." }

#guard (qualitiesFor.modelAt .enacted2020).any fun result =>
  result.expected.subject == ⟨"fixture.owner"⟩ &&
    result.expected.property == [⟨"fixture.x"⟩, ⟨"fixture.y"⟩]

#guard (qualitiesFor.modelAt .amended2021).any fun result =>
  result.expected.subject == ⟨"fixture.owner"⟩ &&
    result.expected.property == [⟨"fixture.x"⟩, ⟨"fixture.y"⟩, ⟨"fixture.z"⟩]

#guard ((qualitiesFor.retainedSyntax .amended2021).join).any fun selected =>
  (qualitiesFor.retainedSource.evaluate .enacted2020 selected).isNone

#guard ((qualitiesFor.retainedSyntax .amended2021).join).any fun selected =>
  let misattached : ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
    selected.fold fun label children =>
      match label with
      | .terminal cat text =>
        let cat := if cat.anchor.any (·.slot == `z) then { cat with dependency := none } else cat
        RoseTree.node (.terminal cat text) children
      | _ => RoseTree.node label children
  (misattached.components.map (·.text)) == (selected.components.map (·.text)) &&
    (qualitiesFor.retainedSource.evaluate .amended2021 selected).isSome &&
    (qualitiesFor.retainedSource.evaluate .amended2021 misattached).isNone

-- The whole list can have a source window. Each present member contributes
-- one structured value even when that value has two source anchors.
formalized_article changingPairs retained_from .enacted2020 where
  | S pairsFor source 53 "1"
      ({ conclusion := "Edition-local paired properties.", scopeNote := "Read the active phrase.",
         value := some description })
    | NOUN model description := PropertyAttribution.mk
      | NOUN "A" => model carrier : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
      | NOUN retained_from .amended2021
        | NOUN
          | ADJ "W" => model w : ObjectId := ⟨"fixture.w"⟩ => { explanation := "Modifier." }
          | NOUN "X" => model x : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Head." }
        | NOUN .conj
          | ADJ "Y" => model y : ObjectId := ⟨"fixture.y"⟩ => { explanation := "Modifier." }
          | NOUN "Z" => model z : ObjectId := ⟨"fixture.z"⟩ => { explanation := "Head." }

#guard (pairsFor.modelAt .enacted2020).any fun result =>
  result.expected.subject == ⟨"fixture.owner"⟩ && result.expected.property.isEmpty

#guard (pairsFor.modelAt .amended2021).any fun result =>
  result.expected.subject == ⟨"fixture.owner"⟩ &&
    result.expected.property == [(⟨"fixture.w"⟩, ⟨"fixture.x"⟩), (⟨"fixture.y"⟩, ⟨"fixture.z"⟩)]

#guard ((pairsFor.retainedSyntax .amended2021).join).any fun selected =>
  let incomplete : ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
    selected.fold fun label (children : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
      RoseTree.node label (children.filter fun child =>
        !child.value.cat.anchor.any (·.slot == `z))
  (pairsFor.retainedSource.evaluate .amended2021 selected).isSome &&
    (pairsFor.retainedSource.evaluate .amended2021 incomplete).isNone &&
    (pairsFor.retainedSource.evaluate .enacted2020 selected).isNone

formalized_article lexicalNames retained_from .enacted2020 where
  | S namesFor source 54 "1"
      ({ conclusion := "Named written occurrences.", scopeNote := "Read the active spelling.",
         value := some (always, amendment) })
    | NOUN "A" as always
    | NOUN "B" retained_from .amended2021 as amendment

#guard (namesFor.modelAt .enacted2020).any fun result =>
  result.expected == ("A", none)

#guard (namesFor.modelAt .amended2021).any fun result =>
  result.expected == ("A", some "B")

#guard ((namesFor.retainedSyntax .amended2021).join).any fun tree =>
  (namesFor.retainedSource.evaluate .enacted2020 tree).isNone

#guard
  let ref := subjectItem.itemRef
  let old := (referringItem.modelAt .enacted2020).map (·.reading.source)
  let new := (referringItem.modelAt .amended2021).map (·.reading.source)
  let valid := fun citing position => (ref.resolve? citing).any fun use =>
    use.target.provision.paragraph == position && use.value == referringItem.direct
  old.any (fun citing => valid citing "2") && new.any (fun citing => valid citing "1") &&
    new.any fun citing =>
      let rebind := fun targets => ClauseTree.bindField subjectItem.syntax
        (some { slot := `item, role := PhraseKind.sentence }) ref.field subjectItem.model
        targets (admitsSource := ref.admitsSource)
      let wrong := ref.targets.map fun m => { m with reading.source.provision.paragraph := "2" }
      ((rebind ref.targets).resolve? citing).isSome &&
        ((rebind wrong).resolve? citing).isNone &&
        ((rebind (ref.targets ++ ref.targets)).resolve? citing).isNone &&
        (ref.resolve? { citing with provision.law := .registered "another" }).isNone &&
        (ref.resolve? { citing with provision.edition := "missing" }).isNone

#guard
  let ask := fun edition day known => do
    let citing ← referringItem.modelAt edition
    let question : Terminology.QueryContext ObjectId Bool Nat ObjectId :=
      ⟨citing.reading, fun _ _ _ => true, fun _ _ _ _ => true,
        fun value _ available => if available then some value else none⟩
    subjectItem.itemRef.queryUseAt question CnLaw.TemporalValidity.dateClock day known
  ask .enacted2020 20201231 true == some referringItem.direct &&
    ask .amended2021 20210101 true == some referringItem.direct &&
    (ask .enacted2020 20210101 true).isNone &&
    (ask .amended2021 20201231 true).isNone &&
    (ask .amended2021 20210101 false).isNone

-- The same typed projection applies to the selected edition, not a fixed list.
formalized_article typedChanging retained_from .enacted2020 where
  | S typedMembers source 55 "1"
      ({ conclusion := "Typed edition members.", scopeNote := "Use active nodes.", value := some members })
    | NOUN as members : Int
      | NOUN "A" => model first : Nat := 1 => { explanation := "First." }
      | NOUN "B" .conj => model second : Int := (2 : Int) => { explanation := "Second." }
      | NOUN "C" .conj retained_from .amended2021 =>
          model third : Nat := 3 => { explanation := "Third." }
#guard (typedMembers.modelAt .enacted2020).any fun result => result.expected == ([1,2] : List Int)
#guard (typedMembers.modelAt .amended2021).any fun result => result.expected == ([1,2,3] : List Int)

#guard (typedMembers.members.queryAt .enacted2020).any fun query =>
  (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
    selected.model.expected == ([1,2] : List Int) && selected.quotation == "AB"
#guard (typedMembers.members.queryAt .amended2021).any fun query =>
  (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
    selected.model.expected == ([1,2,3] : List Int) && selected.quotation == "ABC"
#guard (typedMembers.third.queryAt .enacted2020).isNone
#guard (typedMembers.third.queryAt .amended2021).any fun query =>
  (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
    selected.model.expected == (3 : Nat) && selected.quotation == "C"
#guard [.enacted2020, .amended2021].all fun edition =>
  (typedMembers.second.queryAt edition).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected == (2 : Int) && selected.quotation == "B"

#guard
  match typedMembers.queryAt .enacted2020, typedMembers.queryAt .amended2021 with
  | some early, some later =>
    (early.evaluate SourceModelCase.selected).toOption.any
      (fun model => model.expected == ([1,2] : List Int) &&
        model.reading.source.provision.edition == "2020-01-01") &&
    (later.evaluate SourceModelCase.selected).toOption.any
      (fun model => model.expected == ([1,2,3] : List Int) &&
        model.reading.source.provision.edition == "2021-01-01") &&
    (({ early with originCertificate := none, tree := later.tree }).evaluate SourceModelCase.selected).isOk == false
  | _, _ => false

#guard
  match subjectItem.queryAt .enacted2020, subjectItem.queryAt .amended2021 with
  | some early, some later =>
    early.reading.source.provision.paragraph == "2" &&
    later.reading.source.provision.paragraph == "1" &&
    (({ early with value := later.value }).evaluate SourceModelCase.selected).isOk == false
  | _, _ => false

#guard
  (RetainedSource.declaredQueryAt? ``typedMembers.modelAt (CnLaw.Edition.QueryScope.from articlePreparedWindows [.enacted2020])
    typedMembers.retainedSource .amended2021).isNone



-- Apposition is an ordinary typed direct dependent. A grammatical
-- introducer never becomes another model; the selected conjuncts do.
formalized_article appositionalFixture retained_from .enacted2020 where
  | S appositional source 67 "1"
    | NOUN model explanation := PropertyAttribution.mk
      | NOUN "kind" => model category : ObjectId := ⟨"fixture.category"⟩ => { explanation := "Head." }
      | PUNCT ","
      | NOUN .appos
        , { description := "The dependent explains the head." }
        | ADV "namely", { explanation := "Introducer.", value := .fromSyntax }
        | NOUN as forms
          | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
          | CCONJ "and", { explanation := "Coordinates." }
          | NOUN "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }

#guard appositional.explanation.subject == appositional.category &&
  appositional.explanation.property == [appositional.first, appositional.second]

formalized_article retainedAppositionalFixture retained_from .enacted2020 source 68 where
  | S retainedAppositional source "1" retained_from .enacted2020 through .enacted2020
      source "2" retained_from .amended2021
      ({ conclusion := "One apposition.", scopeNote := "Use the selected source.", value := some explanation })
    | NOUN model explanation := PropertyAttribution.mk
      | NOUN .appos
        | ADV "namely", { explanation := "Introducer.", value := .fromSyntax }
        | NOUN as forms
          | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
          | NOUN "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      | NOUN "kind" => model category : ObjectId := ⟨"fixture.category"⟩ => { explanation := "Head." }

#guard [.enacted2020, .amended2021].all fun edition =>
  (retainedAppositional.modelAt edition).any fun result =>
    result.expected.subject == ⟨"fixture.category"⟩ &&
    result.expected.property == [⟨"fixture.a"⟩, ⟨"fixture.b"⟩]


-- Unmarked extra content must not be silently selected by lexical head order.
/-- error: apposition needs one typed content operand -/
#guard_msgs in
formalized_article ambiguousAppositionFixture retained_from .enacted2020 where
  | S ambiguousApposition source 69 "1"
    | NOUN model explanation := PropertyAttribution.mk
      | NOUN "kind" => model category : ObjectId := ⟨"fixture.category"⟩ => { explanation := "Head." }
      | NOUN .appos
        | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
        | NOUN "B" => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }



-- Source-order compositions skip the same bare grammatical separators as
-- role-ordered ones. Punctuation is never an unnamed semantic operand.
formalized_article separatorCompositionFixture retained_from .enacted2020 where
  | S separateComposition source 70 "1"
    | S model coordinated := Prod.mk
      | S model pair := Prod.mk
        | NOUN "agent" .nsubj => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Subject." }
        | AUX "is" .cop, { explanation := "Copula.", value := .fromSyntax }
        | NOUN "basis" => model basis : ObjectId := ⟨"fixture.basis"⟩ => { explanation := "Property." }
      | PUNCT ","
      | VERB .conj model action : ObjectId := ⟨"fixture.action"⟩
        | VERB "combine", { explanation := "Second feature.", value := .term separateComposition.action }
      | PART "of", { explanation := "Relative marker.", value := .fromSyntax }

#guard separateComposition.coordinated ==
  ((separateComposition.agent, separateComposition.basis), separateComposition.action)

-- A normal nested subject/predicate tree derives the same grammatical
-- frame without flattening the object or manually repeating named operands.
formalized_article nestedPredicateFixture retained_from .enacted2020 where
  | S nestedPredicate source 71 "1" model frame := PredicateArguments.ofPredicate
    | NOUN .nsubj model actor : ObjectId := ⟨"fixture.actor"⟩
      | ADJ "local"
      | NOUN "body", { explanation := "Actor.", value := .term nestedPredicate.actor }
    | VERB model predicate := Prod.mk
      | VERB "operate" => model action : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Action." }
      | NOUN .obj model qualification := PropertyAttribution.mk
        | S .acl model condition : ObjectId := ⟨"fixture.qualifier"⟩
          | VERB "specified", { explanation := "Qualifier.", value := .term nestedPredicate.condition }
        | NOUN "system" => model system : ObjectId := ⟨"fixture.system"⟩ => { explanation := "Object." }
    | PUNCT "."

#guard nestedPredicate.frame.subject == nestedPredicate.actor
#guard nestedPredicate.frame.predicate == nestedPredicate.action
#guard nestedPredicate.frame.object.subject == nestedPredicate.system
#guard nestedPredicate.frame.object.property == nestedPredicate.condition

-- A source order with the predicate before its subject, and the object
-- before its verb, still derives the same roles from the marked tree.
formalized_article reorderedPredicateFixture retained_from .enacted2020 where
  | S reorderedPredicate source 72 "1" model frame := PredicateArguments.ofPredicate
    | VERB model predicate := Prod.mk
      | NOUN "system" .obj => model system : ObjectId := ⟨"fixture.system"⟩ => { explanation := "Object." }
      | VERB "operate" => model action : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Action." }
    | NOUN "body" .nsubj => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Subject." }
    | PUNCT "."

#guard reorderedPredicate.frame.subject == reorderedPredicate.actor
#guard reorderedPredicate.frame.predicate == reorderedPredicate.action
#guard reorderedPredicate.frame.object == reorderedPredicate.system

-- Review-only particles convey the grammatical relation without supplying
-- another semantic operand or overriding the actual head-first order.
formalized_article nominalParticleFixture retained_from .enacted2020 where
  | S nominalParticle source 73 "1"
    | NOUN model qualified := PropertyAttribution.mk
      | NOUN "collective" .compound =>
          model modifier : ObjectId := ⟨"fixture.collective"⟩ => { explanation := "Modifier." }
      | NOUN "economy" =>
          model head : ObjectId := ⟨"fixture.economy"⟩ => { explanation := "Head." }
      | PART "of", { explanation := "Grammatical particle.", value := .fromSyntax }

#guard nominalParticle.qualified.subject == nominalParticle.head
#guard nominalParticle.qualified.property == nominalParticle.modifier

section WholePhraseConditions
open CnLaw.Organization

formalized_article outerConditionFixture retained_from .enacted2020 where
  | S qualifiedEvidence source 74 "1"
    model action : ObjectId := ⟨"fixture.action"⟩
    | NOUN condition qualified
      | NOUN model qualified : ObjectId := ⟨"fixture.qualified"⟩
        | NOUN "type" .compound => model modifier : ObjectId := ⟨"fixture.modifier"⟩ => { explanation := "Modifier." }
        | NOUN "body", { explanation := "Whole qualified term.", value := .term qualifiedEvidence.qualified }
    | VERB "act", { explanation := "Result.", value := .term qualifiedEvidence.action }

#guard
  (qualifiedEvidence.syntax.fieldOccurrence? ``qualifiedEvidence.qualified).isSome &&
  (qualifiedEvidence.syntax.compileBoundConditions (Facts := ObjectId → FactStatus)).toOption.any
    (fun plan => plan.evaluate (fun key => if key == qualifiedEvidence.qualified then .established else .negated) == .established &&
     plan.evaluate (fun key => if key == qualifiedEvidence.modifier then .established else .undetermined) == .undetermined)

formalized_article directConditionFixture retained_from .enacted2020 where
  | S directEvidence source 75 "1"
    model action : ObjectId := ⟨"fixture.action"⟩
    | NOUN condition qualified model qualified : ObjectId := ⟨"fixture.direct"⟩
      | NOUN "type" .compound => model modifier : ObjectId := ⟨"fixture.modifier"⟩ => { explanation := "Modifier." }
      | NOUN "body", { explanation := "Whole qualified term.", value := .term directEvidence.qualified }
    | VERB "act", { explanation := "Result.", value := .term directEvidence.action }

#guard
  (directEvidence.syntax.compileBoundConditions (Facts := ObjectId → FactStatus)).toOption.any
    (fun plan => plan.evaluate (fun key => if key == directEvidence.qualified then .established else .negated) == .established)
-- A governed subject may itself be the whole nominal condition.
formalized_article subjectPhraseConditionFixture retained_from .enacted2020 where
  | S subjectEvidence source 76 "1"
    | NOUN .nsubj condition qualified model qualified : ObjectId := ⟨"fixture.subject"⟩
      | NOUN "type" .compound => model modifier : ObjectId := ⟨"fixture.modifier"⟩ => { explanation := "Modifier." }
      | NOUN "body", { explanation := "Whole subject.", value := .term subjectEvidence.qualified }
    | VERB model effect := NKind.duty
      | VERB "act" => model action : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Action." }
#guard
  let statuses := [FactStatus.established, .negated, .undetermined]
  statuses.all fun status => subjectEvidence.effect.activeStatus
    (.established, fun object => if object == subjectEvidence.qualified then status else .negated) == status

formalized_article adjunctionPhraseConditionFixture retained_from .enacted2020 where
  | S adjunctEvidence source 77 "1"
    model action : ObjectId := ⟨"fixture.action"⟩
    | ADP .adjunction condition qualified model qualified : ObjectId := ⟨"fixture.scope"⟩
      | ADP "within"
      | NOUN "limits", { explanation := "Whole scope.", value := .term adjunctEvidence.qualified }
    | VERB "act", { explanation := "Result.", value := .term adjunctEvidence.action }
#guard (adjunctEvidence.syntax.compileBoundConditions (Facts := ObjectId → FactStatus)).toOption.any
  (fun plan => plan.evaluate (fun object => if object == adjunctEvidence.qualified then .established else .negated) == .established)
-- A derived relationship describes its arguments rather than replacing them.
-- Its actual lexical head is still available to an explicitly selected condition.
formalized_article derivedPhraseArgumentFixture retained_from .enacted2020 where
  | S derivedEvidence source 79 "1"
    model action : ObjectId := ⟨"fixture.action"⟩
    | NOUN condition target
      | NOUN model related := PropertyAttribution.mk
        | NOUN "type" .compound => model qualifier : ObjectId := ⟨"fixture.qualifier"⟩ => { explanation := "Qualifier." }
        | NOUN "scope" => model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }
    | VERB "act", { explanation := "Result.", value := .term derivedEvidence.action }
#guard (derivedEvidence.syntax.compileBoundConditions (Facts := ObjectId → FactStatus)).toOption.any
  (fun plan => plan.evaluate (fun object => if object == derivedEvidence.target then .established else .negated) == .established &&
   plan.evaluate (fun object => if object == derivedEvidence.qualifier then .established else .undetermined) == .undetermined)

-- An enclosing condition may select the owned phrase, not tunnel into
-- its lexical qualifiers, which remain syntactic/semantic parts of it.
/-- error: condition must name a unique operand within this scope -/
#guard_msgs in
formalized_article nestedQualifierRejected retained_from .enacted2020 where
  | S wrongQualifier source 78 "1"
    | NOUN condition modifier
      | NOUN model qualified : ObjectId := ⟨"fixture.qualified"⟩
        | NOUN "type" .compound => model modifier : ObjectId := ⟨"fixture.modifier"⟩ => { explanation := "Not a separate input." }
        | NOUN "body", { explanation := "Whole term.", value := .term wrongQualifier.qualified }

-- The same source-driven condition adapter applies to each actual nominal
-- conjunct. Neither the case reader nor the author names a second collection.
formalized_article sharedNominalQualificationFixture retained_from .enacted2020 where
  | S qualifiedMembers source 80 "1"
    | VERB
      | VERB "protect" => model action : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Effect." }
      | NOUN model rule := qualifiedMembers.action
        | ADJ .adjunction condition qualified, { description := "Shared restriction.", adjunctDistribution := .distributive }
          | ADJ "eligible" => model qualified : ObjectId := ⟨"fixture.eligible"⟩ => { explanation := "Restriction." }
        | NOUN
          | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
          | CCONJ "and"
          | NOUN "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }

#guard
  let field := clause_field qualifiedMembers.model.Shape.rule
  let facts := fun condition member =>
    if condition != qualifiedMembers.qualified then FactStatus.negated
    else if member == qualifiedMembers.first then .established else .undetermined
  let answer := qualifiedMembers.rule.query.evaluate (⟨.established, facts⟩ : QualifiedMemberCase)
  answer.toOption == (qualifiedMembers.syntax.queryQualifiedMembers qualifiedMembers.model field .established facts).toOption &&
  answer.toOption == some [(qualifiedMembers.action, qualifiedMembers.first, .established),
    (qualifiedMembers.action, qualifiedMembers.second, .undetermined)]

#guard
  let field := clause_field qualifiedMembers.model.Shape.rule
  let tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := qualifiedMembers.syntax
  let collective : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    match label with
    | .phrase cat kind => RoseTree.node
        (.phrase { cat with note := cat.note.map fun note =>
          { note with adjunctDistribution := .collective } } kind) children
    | _ => RoseTree.node label children
  match collective.queryQualifiedMembers qualifiedMembers.model field .established (fun _ _ => .established) with
  | .error .invalidScope => true
  | _ => false

-- Only the current member's model determines its identity. There is no
-- parallel group list that can outlive a change to its node binding.
#guard
  let field := clause_field qualifiedMembers.model.Shape.rule
  let replacement : ObjectId := ⟨"fixture.replaced"⟩
  let tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := qualifiedMembers.syntax
  let altered : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.objectBinding.any (fun pair => pair.2 == qualifiedMembers.first) then
      node.withObjectBinding (label.cat.objectBinding.map fun pair => (pair.1, replacement))
    else node
  let absent : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.objectBinding.any (fun pair => pair.2 == qualifiedMembers.first) then
      node.withObjectBinding none
    else node
  let facts := fun _ member => if member == replacement then FactStatus.established else .undetermined
  (altered.queryQualifiedMembers qualifiedMembers.model field .established facts).toOption ==
    some [(qualifiedMembers.action, replacement, .established),
      (qualifiedMembers.action, qualifiedMembers.second, .undetermined)] &&
  (match absent.queryQualifiedMembers qualifiedMembers.model field .established facts with
    | .error .invalidScope => true
    | _ => false)

-- The direct source owns the shared subject and object. Neither a group
-- name nor an author-built relation list is needed to recover each frame.
formalized_article sharedPredicateFramesFixture retained_from .enacted2020 where
  | S sharedFrames source 81 "1"
    model effect : NKind := .duty
    | NOUN "body" .nsubj => model body : ObjectId := ⟨"fixture.body"⟩ => { explanation := "Subject." }
    | VERB
      | NOUN .obj model targetDetails := PropertyAttribution.mk
        | NOUN .adjunction
          | NOUN "local" => model localScope : ObjectId := ⟨"fixture.local"⟩ => { explanation := "Modifier." }
          | PART "of", { explanation := "Relation.", value := .fromSyntax }
        | NOUN "matter" => model matter : ObjectId := ⟨"fixture.matter"⟩ => { explanation := "Object." }
      | VERB
        | VERB "help" => model help : ObjectId := ⟨"fixture.help"⟩ => { explanation := "Action." }
        | CCONJ "and"
        | VERB "protect" .conj => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Action." }

#guard
  (sharedFrames.query.evaluate SourceStructureCase.predicateFrames).toOption ==
    some [⟨sharedFrames.body, sharedFrames.help, sharedFrames.matter⟩,
      ⟨sharedFrames.body, sharedFrames.protect, sharedFrames.matter⟩]

#guard
  let tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := sharedFrames.syntax
  let makeMissing := fun key => tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.objectBinding.any (fun pair => pair.2 == key) then node.withObjectBinding none else node
  [sharedFrames.body, sharedFrames.matter, sharedFrames.help].all fun key =>
    match ({ sharedFrames.query with originCertificate := none, tree := makeMissing key }).evaluate SourceStructureCase.predicateFrames with
    | .error .invalidScope => true
    | _ => false

-- A local paired condition and a distributive member condition use the
-- same rule query. The actual source modifier and stipulated subject,
-- rather than author-supplied identifiers, select their observations.
formalized_article pairedMemberEvidenceFixture retained_from .enacted2020 where
  | S pairedMembers source 82 "1"
    | NOUN "body" .nsubj => model body : ObjectId := ⟨"fixture.body"⟩ => { explanation := "Party." }
    | VERB
      | VERB "protect" => model effect : NKind := .duty => { explanation := "Effect." }
      | NOUN model rule := pairedMembers.effect
        | NOUN .adjunction condition holder
          , { description := "Shared holder.", adjunctDistribution := .distributive }
          | NOUN
            | ADJ "local" .amod => model nature : ObjectId := ⟨"fixture.local"⟩ => { explanation := "Nature." }
            | NOUN "holder" => model holder : ObjectId := ⟨"fixture.holder"⟩ => { explanation := "Holder." }
          | PART "of", { explanation := "Relation.", value := .fromSyntax }
        | ADJ .adjunction condition eligible
          , { description := "Each member's eligibility.", adjunctDistribution := .distributive }
          | ADJ "eligible" => model eligible : ObjectId := ⟨"fixture.eligible"⟩ => { explanation := "Qualification." }
        | NOUN
          | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
          | CCONJ "and"
          | NOUN "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }

#guard
  let field := clause_field pairedMembers.model.Shape.rule
  let classify := fun object nature =>
    if object == pairedMembers.holder && nature == pairedMembers.nature then FactStatus.established else .negated
  let assess := fun qualification member =>
    if qualification != pairedMembers.eligible then FactStatus.negated
    else if member == pairedMembers.first then .established else .undetermined
  let tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := pairedMembers.syntax
  let result := (pairedMembers.rule.query.evaluate (⟨.established, pairedMembers.body, classify, assess⟩ : PartyQualifiedMemberCase)).toOption
  result == (tree.queryQualifiedMembersForParty pairedMembers.model field .established pairedMembers.body classify assess).toOption &&
  result == some [(.duty, pairedMembers.first, .established), (.duty, pairedMembers.second, .undetermined)] &&
  (tree.queryQualifiedMembersForParty pairedMembers.model field .established ⟨"fixture.different"⟩ classify assess).toOption ==
    some [(.duty, pairedMembers.first, .negated), (.duty, pairedMembers.second, .negated)]

#guard
  let tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := pairedMembers.syntax
  let field := clause_field pairedMembers.model.Shape.rule
  let wrong : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.objectBinding.any (fun pair => pair.2 == pairedMembers.nature) then node.withDependency .obj else node
  match wrong.queryQualifiedMembersForParty pairedMembers.model field .established pairedMembers.body
    (fun _ _ => .established) (fun _ _ => .established) with
  | .error .invalidScope => true
  | _ => false

end WholePhraseConditions

end CnLaw.MovingCitation

open Lean Elab Command CnLaw.Syntax
namespace DependencyFixture
@[formalized_node_payload] def a : Nat := 1
@[formalized_node_payload] def b : Nat := 1
def nested := a
def nestedAgain := nested
def direct := a
def throughAlias := let result := nestedAgain; result
def shadowed := let a := b; a
def unused := let _unused := a; b
private def dependencies (id : Name) : CommandElabM NameSet := do
  let env ← getEnv
  let info ← getConstInfo id
  let some body := info.value? | throwError "expected a definition"
  liftTermElabM <| resolvedValueInputs body id (formalizedNodePayloadTag.hasTag env)
run_cmd do
  for id in [``direct, ``throughAlias] do
    unless (← dependencies id).toList == [``a] do throwError "lost resolved source"
  for id in [``shadowed, ``unused] do
    unless (← dependencies id).toList == [``b] do throwError "bound the wrong source"
end DependencyFixture


-- Nested shared identity conditions use an automatically generated rule query.
namespace ScopeFixture
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization
edition_family for registered "fixture-scope" titled "Scope fixture" where
  enacted ("2020-01-01", 20200101)
formalized_article classScopeFixture retained_from .enacted2020 where
  | S scopedFixture source 83 "1" model rule := scopedFixture.kind
    | NOUN .all
      | ADP .adjunction condition place
        , { description := "Shared place.", adjunctDistribution := .distributive }
        | ADP "within"
        | NOUN
          | NOUN "place" => model place : ObjectId := ⟨"fixture.place"⟩ => { explanation := "Place." }
        | PART "of", { explanation := "Relation.", value := .fromSyntax }
      | NOUN .any
        | NOUN condition first
          | ADJ "qualified"
          | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
        | CCONJ "or"
        | NOUN .conj condition second
          | ADJ "qualified"
          | NOUN "B" => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
        | CCONJ "or"
        | NOUN .conj condition third
          | NOUN "C" => model third : ObjectId := ⟨"fixture.c"⟩ => { explanation := "Third." }
    | VERB
      | AUX "must" => model kind : NKind := .duty => { explanation := "Duty." }
      | VERB "act"
#guard (scopedFixture.rule.query.evaluate (⟨.established,
  fun id => if id == scopedFixture.place || id == scopedFixture.second then .established else .negated⟩ :
    RuleCase (ObjectId → FactStatus))).toOption.map (·.status) == some .established
#guard (scopedFixture.rule.query.evaluate (⟨.established,
  fun id => if id == scopedFixture.second then .established else .negated⟩ :
    RuleCase (ObjectId → FactStatus))).toOption.map (·.status) == some .negated
end ScopeFixture

namespace ScopeFixture

-- A type-parameterized evidence reader may take its binder implicitly.
-- The generated source query instantiates that actual binder instead
-- of accidentally supplying a type as the reader's first case value.
formalized_article implicitEvidenceKeyArticle retained_from .enacted2020 where
  | S implicitEvidenceKey source 919 "1" model result : CnLaw.NKind := .duty
    | NOUN
      | NOUN "事项"
      , { formalization := fun node =>
          model reader := (fun {Key : Type} (key : Key) => key) => node }

#guard (implicitEvidenceKey.reader.query Nat).value 42 == 42
#guard (implicitEvidenceKey.reader.queryAt .enacted2020 Nat).any (fun query =>
  query.value 17 == 17)

end ScopeFixture
