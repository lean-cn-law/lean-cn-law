import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Reference.Selected
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Threshold
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Quantitative.NumericBounds
import CnLaw.Kernel.Quantitative.ThresholdChange

/-! Synthetic source and selected static data, not a statement of law.
The author command stores grammar, addresses and semantic markers. A
consumer must never recreate the retired generated sentence Shape/query ABI. -/
namespace CnLaw.AuthorMinimalArticle
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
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

private abbrev Input := Article Edition Label Bindings

-- Independent source text, rather than the author's inferred quotation.
private def selectedRegistry (a : Input)
    (print : Lean.Name → Option (ArticleId × String × String)) : Option (Registry Edition) := do
  let pin := fun (id : ProvisionId) (e : Edition) => do
    let sentence ← a.sentences.find? fun s => a.key s.owner == id
    let ref ← editionFamily.reference? e
    let (number,para,words) ← print sentence.owner
    return (⟨id,⟨"fixture","digest",number,[← para.toNat?]⟩,.paragraph para,
      LawSource.SourceText.inEdition ref number para words⟩ : Site)
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? fun e => editionFamily.reference? e == some ref
    pin id e) pin [a]).toOption

-- The authoring prefix must not reserve an ordinary Lean name.
example (model : Nat → Nat) : model (1 + 0) = model 1 := rfl

formalized_article argumentExample retained_from .enacted2020 where
  | S predication source 1 "1"
    | NOUN "A" .nsubj => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "V" => model action : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Action." }
      | NOUN "B" .obj => model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }

-- Check each real role. Swapping subject and object is observable even
-- when the source words and ObjectId type remain unchanged.
private def argumentChecks : Option Bool := do
  let db ← selectedRegistry argumentExample fun n => if n == `predication then some (1,"1","AVB") else none
  let key := argumentExample.key `predication
  let s ← (db.atEdition key .enacted2020).toOption
  let v ← (query s `predication.action).toOption
  let p ← v.cursor.predication.toOption
  let a ← (query s `predication.agent).toOption
  let b ← (query s `predication.target).toOption
  let p1 := {p.subject.node.row with grammar := {p.subject.node.row.grammar with dependency := some .obj}}
  let p2 := {p.object.node.row with grammar := {p.object.node.row.grammar with dependency := some .nsubj}}
  let changed ← certify ((s.record.tree.rows.set p.subject.id p1).set p.object.id p2)
  guard (changed.index.text == s.record.tree.index.text && !validate s s.record.site changed.rows)
  return p.subject.id == a.id && p.object.id == b.id &&
    p.subject.identity == some ⟨"fixture.agent"⟩ && p.object.identity == some ⟨"fixture.target"⟩ &&
    (evidence a).first == 0 && (evidence b).first == 2 &&
    (query s `predication.nonexistent).toOption.isNone
#guard argumentChecks == some true

-- Same spelling and the same legal identity are separate occurrences.
-- No unique sentence result is guessed from an author function body.
formalized_article repeatedExample retained_from .enacted2020 where
  | S repeated source 2 "1"
    | NOUN "X" .nsubj => model actor : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Agent." }
    | VERB
      | VERB "acts" => model operation : ObjectId := ⟨"fixture.op"⟩ => { explanation := "Act." }
      | NOUN "X" .obj => model other : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Other." }

private def repeatedChecks : Option Bool := do
  let db ← selectedRegistry repeatedExample fun _ => some (2,"1","XactsX")
  let s ← (db.atEdition (repeatedExample.key `repeated) .enacted2020).toOption
  let x ← (query s `repeated.actor).toOption
  let y ← (query s `repeated.other).toOption
  let v ← (query s `repeated.operation).toOption
  let p ← v.cursor.predication.toOption
  return x.id != y.id && x.cursor.identity == y.cursor.identity &&
    p.subject.id == x.id && p.object.id == y.id &&
    (evidence x).first == 0 && (evidence y).first == 5
#guard repeatedChecks == some true

-- An explicit term reference remains one leaf; it resolves through the
-- selected edition to the actual independently verified source span.
formalized_article phraseExample retained_from .enacted2020 where
  | S directed source 13 "1"
    | NOUN export_term routeTerm
      | NOUN "A" => model origin : ObjectId := ⟨"a"⟩ => { explanation := "Origin." }
      | NOUN "B" .conj => model target : ObjectId := ⟨"b"⟩ => { explanation := "Target." }
    | PUNCT "."
  | S inheritedRoute source 13 "2"
    | NOUN "AB" => use_term directed.routeTerm => { explanation := "Same route." }

private def phraseChecks : Option Bool := do
  let db ← selectedRegistry phraseExample fun n =>
    if n == `directed then some (13,"1","AB.") else if n == `inheritedRoute then some (13,"2","AB") else none
  let orig ← (db.atEdition (phraseExample.key `directed) .enacted2020).toOption
  let cite ← (db.atEdition (phraseExample.key `inheritedRoute) .enacted2020).toOption
  let uses ← cite.termUses.toOption
  let defs ← orig.declarations.toOption
  let [use] := uses | none
  let [origin] := defs | none
  return origin.term == use.term && origin.firstToken == 0 && origin.tokenCount == 2 &&
    use.firstToken == 0 && use.tokenCount == 1
#guard phraseChecks == some true

-- A coordinator inherits the actual grouping rather than its spelling.
formalized_article collectionExample retained_from .enacted2020 where
  | S grouped source 5 "1"
    | NOUN as members
      | NOUN "A" =>
          model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj =>
          model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
    | CCONJ "or" , { explanation := "Explicit.", value := .term grouped.first }


-- STATIC-BOUNDARY-END collectionExample

private def collectionChecks : Option Bool := do
  let db ← selectedRegistry collectionExample fun _ => some (5,"1","A&Bor")
  let s ← (db.atEdition (collectionExample.key `grouped) .enacted2020).toOption
  let g ← (query s `grouped.members).toOption
  let members ← g.cursor.coordination
  let a ← (query s `grouped.first).toOption
  let b ← (query s `grouped.second).toOption
  let changedRow := {b.node.row with grammar := {b.node.row.grammar with dependency := some .obj}}
  let changed ← certify (s.record.tree.rows.set b.id changedRow)
  return members.members.map (·.id) == [a.id,b.id] &&
    members.members.map (·.identity) == [some ⟨"fixture.a"⟩,some ⟨"fixture.b"⟩] &&
    changed.index.text == s.record.tree.index.text && !validate s s.record.site changed.rows
#guard collectionChecks == some true

-- Evidence roles depend on source occurrences, not names chosen by callers,
-- evidence providers, review strings, or generated positional tuples.
formalized_article conditionRoles retained_from .enacted2020 where
  | S keyedGroup source 152 "1"
    | NOUN .any as inputs
      | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "or"
      | NOUN "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
  | S allGroup source 152 "2"
    | NOUN .all as inputs
      | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "and"
      | NOUN "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }

  | S positionedGroup source 152 "3"
    | NOUN .all as inputs
      | NOUN source "3[1].1"
        | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩
      | NOUN source "3[1].2"
        | NOUN "B" => model second : ObjectId := ⟨"fixture.b"⟩
private def conditionChecks : Option Bool := do
  let db ← selectedRegistry conditionRoles fun n =>
    if n == `keyedGroup then some (152,"1","AorB")
    else if n == `allGroup then some (152,"2","AandB")
    else if n == `positionedGroup then some (152,"3","AB") else none
  let states := [FactStatus.established,.negated,.undetermined]
  for owner in [`keyedGroup,`allGroup,`positionedGroup] do
    let s ← (db.atEdition (conditionRoles.key owner) .enacted2020).toOption
    let g ← (query s (owner ++ `inputs)).toOption
    let first ← (query s (owner ++ `first)).toOption
    let second ← (query s (owner ++ `second)).toOption
    let roster ← g.cursor.enumerationGroup.toOption
    let replay ← match checked : s.locations with
      | .error _ => none
      | .ok index => (g.cursor.enumerationGroupAt index checked).toOption
    guard (replay.members.map (·.id) == roster.members.map (·.id) &&
      replay.modifiers.map (·.id) == roster.modifiers.map (·.id))
    let [left,right] := roster.members | none
    guard (left.node.start ≤ first.id && first.id ≤ left.id &&
      right.node.start ≤ second.id && second.id ≤ right.id)
    for a in states do
      for b in states do
        let actual ← (g.cursor.evaluateMembers (fun c =>
          if c.id == left.id then a else if c.id == right.id then b else .undetermined)).toOption
        guard (actual == if owner == `keyedGroup then a.or b else a.and b)
  return true
#guard conditionChecks == some true

-- Do not silently recover an author's expired generated query interfaces.
run_cmd do
  let env ← Lean.getEnv
  for id in [`CnLaw.AuthorMinimalArticle.predication.model,
      `CnLaw.AuthorMinimalArticle.predication.syntax,
      `CnLaw.AuthorMinimalArticle.predication.query,
      `CnLaw.AuthorMinimalArticle.grouped.members] do
    if env.contains id then throwError "retired generated declaration was rebuilt"

-- All legal bounds still use one comparator, independent of static source.
example (x n : Nat) : NumericComparison.eq.test x n = (x == n) := rfl
example (x n : Nat) : ThresholdChange.holds .lt n x = decide (x < n) := rfl
example (x n : Nat) : ThresholdChange.holds .le n x = decide (x ≤ n) := rfl
example (x n : Nat) : ThresholdChange.holds .ge n x = decide (x ≥ n) := rfl
example (x n : Nat) : ThresholdChange.holds .gt n x = decide (x > n) := rfl
example (x n : Nat) (unit basis) :
    (Quantitative.Bound.mk .eq n unit basis).holds x = (x == n) := rfl
example : True := by
  fail_if_success have : VotingThreshold.ThresholdKind := .lt
  fail_if_success have : ThresholdChange.Op := .eq
  trivial

-- A shared subject and object are read through the predicate path. Their
-- observations are independent; a source key belongs to precisely one act.
formalized_article pairedPredicates retained_from .enacted2020 where
  | S paired source 134 "1"
    | NOUN "A" .nsubj => model actor : ObjectId := ⟨"a"⟩ => { explanation := "Actor." }
    | VERB
      | VERB as verbs
        | VERB "X" => model first : ObjectId := ⟨"x"⟩ => { explanation := "First." }
        | CCONJ "and"
        | VERB "X" .conj => model second : ObjectId := ⟨"y"⟩ => { explanation := "Second." }
      | NOUN "B" .obj => model target : ObjectId := ⟨"b"⟩ => { explanation := "Target." }

private def pairedChecks : Option Bool := do
  let db ← selectedRegistry pairedPredicates fun _ => some (134,"1","AXandXB")
  let s ← (db.atEdition (pairedPredicates.key `paired) .enacted2020).toOption
  let a ← (query s `paired.first).toOption
  let b ← (query s `paired.second).toOption
  let p ← a.cursor.predication.toOption
  let q ← b.cursor.predication.toOption
  guard (a.id != b.id && a.cursor.spelling == b.cursor.spelling &&
    p.subject.id == q.subject.id && p.object.id == q.object.id &&
    p.predicate.identity == some ⟨"x"⟩ && q.predicate.identity == some ⟨"y"⟩)
  let role : FactRole := .relation ⟨"a"⟩ ⟨"x"⟩ ⟨"b"⟩
  let one : FactKey Nat := ⟨s.record.site,a.id,1,role⟩
  let two : FactKey Nat := ⟨s.record.site,b.id,1,role⟩
  return one.read [(one,.established)] == .established &&
    two.read [(one,.established)] == .undetermined &&
    one.read [(one,.established),(one,.negated)] == .undetermined &&
    ({one with instanceId := 2}).read [(one,.established)] == .undetermined
#guard pairedChecks == some true

-- The comparator and exact numerator/denominator are part of the statutory
-- evidence, not positional operands handed to an inferred author function.
formalized_article fractionRule retained_from .enacted2020 where
  | S fraction source 58 "1"
    | NUM "X" => model ratio : VotingThreshold.RatioThreshold := ⟨3,7,.gt⟩ => { explanation := "Share." }

private def thresholdChecks : Option Bool := do
  let db ← selectedRegistry fractionRule fun _ => some (58,"1","X")
  let s ← (db.atEdition (fractionRule.key `fraction) .enacted2020).toOption
  let h ← (query s `fraction.ratio).toOption
  let t ← h.cursor.threshold.toOption
  return t.operands.map (·.id) == [h.id] &&
    (t.evaluate (some 3) (some 7)).toOption == some .negated &&
    (t.evaluate (some 4) (some 7)).toOption == some .established &&
    (t.evaluate none (some 7)).toOption == some .undetermined &&
    (t.evaluate (some 8) (some 7)).toOption.isNone &&
    (t.evaluate (some 0) (some 0)).toOption.isNone
#guard thresholdChecks == some true

-- Source positions and declared modifier relations are independent of
-- lexical meaning. A qualifier must not displace its own nominal head.
formalized_article ancestorExample retained_from .enacted2020 where
  | S nesting source 2 "1"
    | NOUN as phrase
      | ADJ "type" .amod => model qualifier : ObjectId := ⟨"example.type"⟩ => { explanation := "Qualifier." }
      | NOUN as inner
        | NOUN "owner" .nmod => model owner : ObjectId := ⟨"example.owner"⟩ => { explanation := "Owner." }
        | NOUN "head" => model headId : ObjectId := ⟨"example.head"⟩ => { explanation := "Actual head." }

private def nominalChecks : Option Bool := do
  let db ← selectedRegistry ancestorExample fun _ => some (2,"1","typeownerhead")
  let s ← (db.atEdition (ancestorExample.key `nesting) .enacted2020).toOption
  let outer ← (query s `nesting.phrase).toOption
  let head ← (query s `nesting.headId).toOption
  let owner ← (query s `nesting.owner).toOption
  let qual ← (query s `nesting.qualifier).toOption
  let actual ← outer.cursor.nominalHead.toOption
  let deps ← (outer.cursor.nominalDependents fun d => d == .nmod || d == .amod).toOption
  return actual.id == head.id && deps.map (·.id) == [owner.id,qual.id] &&
    (outer.cursor.nominalOwner.toOption) == some (some ⟨"example.owner"⟩) &&
    (evidence head).first == 9 && (evidence owner).first == 4 &&
    owner.id != qual.id
#guard nominalChecks == some true

-- Static authoring boundary: lexical facts and source geometry stay authored;
-- query/evidence algebra comes from selected cursors rather than generated functions.
-- Other independent selected-data coverage lives in StaticAscription: checkDefault
-- (scope operands/editions), checkQueries (vote threshold and restriction), checkLocal
-- (attribution and alias locality), checkSharedModel (alias/cycle), checkCrossInstrument,
-- checkExport/checkHistory/datedAlias/checkScopes/auditLinks (source identity),
-- checkInstructions (same-object and operations), checkControlled (event demands),
-- complementOK/exceptionScope (modality/exception boundaries).
private def middleRef := editionFamily.reference? Edition.enacted2020 |>.getD
  ⟨"fixture-author-minimal","2020-01-01"⟩

private def middleSite (id : ProvisionId) : Site :=
  ⟨id,⟨"fixture","digest",7,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition middleRef 7 "1" ""⟩


formalized_article reviewedExample retained_from .enacted2020 where
  | S described source 6 "1"
    | NOUN as names
      | NOUN "A" =>
          model left : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "+", { explanation := "Together." }
      | NOUN "B" .conj =>
          model right : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
-- STATIC-BOUNDARY-END reviewedExample

private def middleDirectGroup (a : Article Edition Label Bindings) (word : String) : Bool :=
  (show Option Bool from do
    let [s] := a.sentences | none
    let t ← (a.plan s >>= (·.treeAt .enacted2020)).toOption
    let ids := (List.range t.index.nodes.size).filter fun id =>
      (t.index.nodes[id]?).any (fun node => node.row.shape == .token word)
    let [id] := ids | none
    let [parent] := t.index.nodes.toList.filter (·.children.contains id) | none
    let [left,link,right] := parent.children | none
    let l ← t.index.nodes[left]?
    let c ← t.index.nodes[link]?
    let r ← t.index.nodes[right]?
    return link == id && parent.row.grammar.category == .lex .NOUN &&
      l.row.shape == .token "A" && c.row.shape == .token word &&
      c.row.grammar.references.isEmpty && r.row.shape == .token "B" &&
      r.row.grammar.dependency == some .conj).getD false

#guard middleDirectGroup reviewedExample "+"

formalized_article modifierExample retained_from .enacted2020 where
  | S qualified source 7 "1"
    | NOUN
      | NOUN .adjunction
        | ADP "of"
        | NOUN "A" =>
            model entity : ObjectId := ⟨"fixture.a"⟩ => { explanation := "Entity." }
        | PART "x", { explanation := "Local modifier." }
      | NOUN "B" =>
          model target : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Target." }
-- STATIC-BOUNDARY-END modifierExample

private def middleLocalModifier : Bool := (show Option Bool from do
  let [s] := modifierExample.sentences | none
  let tree ← (modifierExample.plan s >>= (·.treeAt .enacted2020)).toOption
  let idx := tree.index
  let some entity := idx.named.get? `qualified.entity | none
  let some target := idx.named.get? `qualified.target | none
  let some a := idx.nodes[entity]? | none
  let some b := idx.nodes[target]? | none
  let [modifier] := idx.nodes.toList.filter (·.children.contains entity) | none
  let [adp,member,particle] := modifier.children | none
  let ofNode ← idx.nodes[adp]?
  let xNode ← idx.nodes[particle]?
  let [host] := idx.nodes.toList.filter (·.children.contains target) | none
  let [modifierId,headId] := host.children | none
  let modifierAt ← idx.nodes[modifierId]?
  return member == entity && headId == target && modifierAt.children == modifier.children &&
    modifier.row.grammar.adjunction && !b.row.grammar.adjunction &&
    ofNode.row.shape == .token "of" && xNode.row.shape == .token "x" &&
    (a.row.value.bind List.head?).bind (·.identity) == some ⟨"fixture.a"⟩ &&
    (b.row.value.bind List.head?).bind (·.identity) == some ⟨"fixture.b"⟩).getD false
#guard middleLocalModifier

-- A connector can reference the group but must not become a member or evidence.
formalized_article middleGroupedMembers retained_from .enacted2020 where
  | S middleChoice source 7 "1"
    | NOUN .any model alternatives
      | NOUN "甲"
      | CCONJ "或", { value := .term middleChoice.alternatives }
      | NOUN "乙" .conj

private def middleMemberFacts : Bool := Id.run do
  let k := middleGroupedMembers.key `middleChoice
  let site := {middleSite k with source := LawSource.SourceText.inEdition middleRef 7 "1" "甲或乙"}
  let .ok db := registry editionFamily.reference? (fun _ _ => some site) (fun _ _ => some site) [middleGroupedMembers]
    | return false
  let .ok s := select db k (.unique .enacted2020 middleRef) | return false
  let .ok () := s.auditLocal | return false
  let .ok hit := query s `middleChoice.alternatives | return false
  let some [left, conjunction, right] := hit.cursor.children | return false
  let .ok (.occurrence group) := conjunction.termTarget | return false
  let .error .missingField := left.evaluateMembers (fun _ => .established) | return false
  return group.id == hit.id && [left,right,conjunction].all fun part =>
    let r := group.evaluateMembers (fun m => if m.id == part.id then .established else .negated)
    r.toOption == some (if part.id == conjunction.id then .negated else .established) &&
    (group.evaluateMembers (fun _ => .undetermined)).toOption == some .undetermined

#guard middleMemberFacts

-- The connective and agent are not premises. Check all 27 combinations,
-- including unknown, for the nested middleChoice and common requirement.
formalized_article middleNestedScope retained_from .enacted2020 where
  | S middleRule source 7 "1"
    | S .conditional .not
      | S as routes
        | S
          | VERB "甲" as first
        | CCONJ "或" .any
        | S .conj
          | VERB "乙" as second
      | VERB
        | ADV "并"
        | S
          | NOUN "丙" .nsubj as agent
          | VERB "丁" as required
    | VERB "戊" as consequence

/-- A middleChoice plus a common nested requirement. Neither the named agent
nor the consequence is an input to the governing negation. -/
private def middleNestedPremises : Bool := Id.run do
  let k := middleNestedScope.key `middleRule
  let site := {middleSite k with source := LawSource.SourceText.inEdition middleRef 7 "1" "甲或乙并丙丁戊"}
  let .ok db := registry editionFamily.reference? (fun _ _ => some site) (fun _ _ => some site) [middleNestedScope]
    | return false
  let .ok s := select db k (.unique .enacted2020 middleRef) | return false
  let .ok hit := query s `middleRule | return false
  let .ok plan := interpret hit | return false
  let keys := [`middleRule.first,`middleRule.second,`middleRule.required]
  unless plan.inputs == keys do return false
  let values : List CnLaw.Organization.FactStatus := [.established,.negated,.undetermined]
  return values.all fun a => values.all fun b => values.all fun required =>
    let obs := fun name => ((keys.zip [a,b,required]).lookup name).getD .undetermined
    plan.evaluate obs == ((a.or b).and required).not

#guard middleNestedPremises

-- Distinct occurrences with the same spelling and distinct named legal objects.
formalized_article middleRelations retained_from .enacted2020 where
  | S middlePair source 7 "1"
    | NOUN "A" .nsubj => model origin : ObjectId := ⟨"fixture.a"⟩ => { explanation := "Synthetic source annotation." }
    | VERB
      | VERB "X" => model link : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Synthetic source annotation." }
      | NOUN .obj
        | ADJ "Q" .amod => model qualifier : ObjectId := ⟨"fixture.q"⟩ => { explanation := "Synthetic source annotation." }
        | NOUN "B" => model target : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Synthetic source annotation." }
    | CCONJ "&"
    | VERB .conj
      | VERB "X" => model otherLink : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Synthetic source annotation." }
      | NOUN .obj
        | ADJ "R" .amod => model otherQualifier : ObjectId := ⟨"fixture.r"⟩ => { explanation := "Synthetic source annotation." }
        | NOUN "B" => model otherTarget : ObjectId := ⟨"fixture.c"⟩ => { explanation := "Synthetic source annotation." }

private def middleRelationSources : Bool := (show Option Bool from do
  let [s] := middleRelations.sentences | none
  let t ← (middleRelations.plan s >>= (·.treeAt .enacted2020)).toOption
  let idx := t.index
  let link ← idx.named.get? `middlePair.link
  let otherLink ← idx.named.get? `middlePair.otherLink
  let target ← idx.named.get? `middlePair.target
  let otherTarget ← idx.named.get? `middlePair.otherTarget
  let [first] := idx.nodes.toList.filter (·.children.contains link) | none
  let [second] := idx.nodes.toList.filter (·.children.contains otherLink) | none
  let [_,firstObject] := first.children | none
  let [_,secondObject] := second.children | none
  let a ← idx.nodes[firstObject]?
  let b ← idx.nodes[secondObject]?
  return link != otherLink && target != otherTarget && firstObject != secondObject &&
    a.children.contains target && !a.children.contains otherTarget &&
    b.children.contains otherTarget && !b.children.contains target).getD false

#guard middleRelationSources


private def middleRelationEvidence : Bool := Id.run do
  let k := middleRelations.key `middlePair
  let site := {middleSite k with
    source := LawSource.SourceText.inEdition middleRef 7 "1" "AXQB&XRB"}
  let .ok db := registry editionFamily.reference? (fun _ _ => some site)
    (fun _ _ => some site) [middleRelations] | return false
  let .ok selected := select db k (.unique .enacted2020 middleRef) | return false
  let .ok left := query selected `middlePair.link | return false
  let .ok right := query selected `middlePair.otherLink | return false
  let .ok l := left.cursor.predication | return false
  let .ok r := right.cursor.predication | return false
  let .ok a := l.subject.nominalHead | return false
  let .ok b := l.object.nominalHead | return false
  let .ok c := r.object.nominalHead | return false
  let .error .wrongSource := a.predication | return false
  let leftKey : FactKey Nat := ⟨site,l.predicate.id,1,
    .relation ⟨"fixture.a"⟩ ⟨"fixture.x"⟩ ⟨"fixture.b"⟩⟩
  let rightKey : FactKey Nat := ⟨site,r.predicate.id,1,
    .relation ⟨"fixture.a"⟩ ⟨"fixture.x"⟩ ⟨"fixture.c"⟩⟩
  return a.identity == some ⟨"fixture.a"⟩ && b.identity == some ⟨"fixture.b"⟩ &&
    c.identity == some ⟨"fixture.c"⟩ && l.subject.id == r.subject.id &&
    l.predicate.identity == r.predicate.identity && l.predicate.id != r.predicate.id &&
    leftKey.read [(leftKey,.established)] == .established &&
    rightKey.read [(leftKey,.established)] == .undetermined &&
    leftKey.read [({leftKey with instanceId := 2},.established)] == .undetermined &&
    leftKey.read [(leftKey,.established),(leftKey,.negated)] == .undetermined

#guard middleRelationEvidence

-- Two local objects cannot be silently projected as one source operand.
formalized_article middleAmbiguousRelations retained_from .enacted2020 where
  | S middleAmbiguous source 7 "1"
    | NOUN "A" .nsubj as actor
    | VERB
      | VERB "X" as act
      | NOUN "B" .obj as firstObject
      | NOUN "C" .obj as secondObject

private def middleAmbiguousEvidence : Bool := Id.run do
  let key := middleAmbiguousRelations.key `middleAmbiguous
  let site := {middleSite key with
    source := LawSource.SourceText.inEdition middleRef 7 "1" "AXBC"}
  let .ok db := registry editionFamily.reference? (fun _ _ => some site)
    (fun _ _ => some site) [middleAmbiguousRelations] | return false
  let .ok sel := select db key (.unique .enacted2020 middleRef) | return false
  let .ok act := query sel `middleAmbiguous.act | return false
  let .error .conflict := act.cursor.predication | return false
  return true

#guard middleAmbiguousEvidence

end CnLaw.AuthorMinimalArticle

namespace CnLaw.MovingCitation
open CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization

edition_family for registered "fixture-moving-citation" titled "Moving citation" where
  enacted ("2020-01-01", 20200101)
  amended ("2021-01-01", 20210101)

-- Every check reads the selected occurrence, rather than a generated field,
-- modelAt, or a second interpretation of the authored syntax.
formalized_article movingExample retained_from .enacted2020 source 51 where
  | S subjectItem source "2" retained_from .enacted2020 through .enacted2020
      source "1" retained_from .amended2021
    | NOUN "X" export_term itemTerm => model item : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Object." }
  | S referringItem source "3"
    | NOUN "X" => use_term subjectItem.itemTerm as cited => { explanation := "Selected source term." }
    | NOUN "Y" => model direct := referringItem.cited => { explanation := "Same object." }

formalized_article editionRuleFixture retained_from .amended2021 where
  | S laterRule source 92 "1" model kind : NKind := .duty
    | NOUN condition eligibility
      | NOUN "eligible" => model eligibility : ObjectId := ⟨"fixture.eligible"⟩ => { explanation := "Eligibility." }
    | VERB
      | VERB "act" => model action : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Conduct." }

-- Explicit roles, not token order, determine the arguments and their scope.
formalized_article roleFrameFixture retained_from .enacted2020 where
  | S reorderedFrame source 55 "1"
    | VERB
      | NOUN "target" .obj => model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Predicate." }
    | NOUN "agent" .nsubj => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Subject." }
  | S sharedFrames source 81 "1"
    | NOUN "body" .nsubj => model body : ObjectId := ⟨"fixture.body"⟩ => { explanation := "Subject." }
    | VERB
      | NOUN .obj model targetDetails : SourceOperation := .attribution
        | NOUN "local" .nmod => model localScope : ObjectId := ⟨"fixture.local"⟩ => { explanation := "Modifier." }
        | NOUN "matter" => model matter : ObjectId := ⟨"fixture.matter"⟩ => { explanation := "Object." }
      | VERB
        | VERB "help" => model help : ObjectId := ⟨"fixture.help"⟩ => { explanation := "Action." }
        | CCONJ "and"
        | VERB "protect" .conj => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Action." }

formalized_article retainedRoleFrameFixture retained_from .enacted2020 source 56 where
  | S retainedFrame source "1" retained_from .enacted2020 through .enacted2020
      source "2" retained_from .amended2021
    | VERB
      | NOUN "target" .obj => model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "Target." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Predicate." }
    | NOUN "agent" .nsubj => model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "Subject." }

-- A nested phrase contributes its actual head and local qualification;
-- the old author-built PropertyAttribution/Prod values are not input data.
formalized_article nominalModifierFixture retained_from .enacted2020 where
  | S qualifiedNominal source 59 "1"
    | NOUN "anchor"
    | NOUN retained_from .amended2021
      | PART "also"
      | NOUN model qualified : SourceOperation := .attribution
        | ADJ "qualified" .amod => model propertyValue : ObjectId := ⟨"fixture.property"⟩ => { explanation := "Modifier." }
        | NOUN "object" => model subjectValue : ObjectId := ⟨"fixture.object"⟩ => { explanation := "Head." }
  | S composedExport source 61 "1"
    | NOUN model full : SourceOperation := .attribution
      | NOUN .adjunction .nmod
        | NOUN "owner" => model owner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
        | PART "of"
      | NOUN export_term qualifiedAsset model asset : SourceOperation := .attribution
        | ADJ "qualified" .amod => model qualification : ObjectId := ⟨"fixture.qualification"⟩ => { explanation := "Modifier." }
        | NOUN "asset" => model head : ObjectId := ⟨"fixture.asset"⟩ => { explanation := "Head." }
  | S nestedRetained source 62 "1"
    | NOUN "anchor"
    | NOUN retained_from .amended2021 as group
      | NOUN .adjunction .nmod
        | NOUN "organization" => model organization : ObjectId := ⟨"fixture.organization"⟩ => { explanation := "Organization." }
        | PART "of"
      | NOUN as quantified
        | DET "all" .det => model scope : CnLaw.LegalModel.ScopeQuantifier := .universal => { explanation := "Quantifier." }
        | NOUN "workers" => model workers : ObjectId := ⟨"fixture.workers"⟩ => { explanation := "Workers." }
  | S nominalParticle source 73 "1"
    | NOUN model qualified : SourceOperation := .attribution
      | NOUN "collective" .compound => model modifier : ObjectId := ⟨"fixture.collective"⟩ => { explanation := "Modifier." }
      | NOUN "economy" => model head : ObjectId := ⟨"fixture.economy"⟩ => { explanation := "Head." }
      | PART "of"

-- The enclosing window controls every lexical descendant. A coordination
-- has exactly its active members, including independently typed quantities.
formalized_article inheritedLeafWindowFixture retained_from .enacted2020 where
  | S inheritedLeafWindow source 63 "1"
    | NOUN through .enacted2020
      | NOUN "old" => model oldName : ObjectId := ⟨"fixture.old"⟩ => { explanation := "Earlier." }
      | PART "of"
    | NOUN retained_from .amended2021
      | NOUN "new" => model newName : ObjectId := ⟨"fixture.new"⟩ => { explanation := "Later." }
      | PART "of"
  | S qualitiesFor source 52 "1"
    | NOUN "A" => model owner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
    | ADJ as members
      | ADJ "X" => model x : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Property." }
      | ADJ "Y" .conj => model y : ObjectId := ⟨"fixture.y"⟩ => { explanation := "Property." }
      | ADJ "Z" .conj retained_from .amended2021 => model z : ObjectId := ⟨"fixture.z"⟩ => { explanation := "New property." }
  | S namesFor source 54 "1"
    | NOUN "A" as always
    | NOUN "B" retained_from .amended2021 as amendment
  | S typedMembers source 65 "1"
    | NUM as members
      | NUM "A" => model first : Nat := 1 => { explanation := "First quantity." }
      | NUM "B" .conj => model second : Nat := 2 => { explanation := "Second quantity." }
      | NUM "C" .conj retained_from .amended2021 => model third : Nat := 3 => { explanation := "Third quantity." }
  | S pairsFor source 53 "1"
    | NOUN "A" => model carrier : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
    | NOUN retained_from .amended2021 as members
      | NOUN model first : SourceOperation := .attribution
        | ADJ "W" .amod => model w : ObjectId := ⟨"fixture.w"⟩ => { explanation := "Modifier." }
        | NOUN "X" => model x : ObjectId := ⟨"fixture.x"⟩ => { explanation := "Head." }
      | NOUN .conj model second : SourceOperation := .attribution
        | ADJ "Y" .amod => model y : ObjectId := ⟨"fixture.y"⟩ => { explanation := "Modifier." }
        | NOUN "Z" => model z : ObjectId := ⟨"fixture.z"⟩ => { explanation := "Head." }

-- Genuine apposition supplies a typed interpretative marker and the directly
-- governed supplement. An introducer is not a third member of the group.
formalized_article appositionalFixture retained_from .enacted2020 where
  | S appositional source 67 "1"
    | NOUN
      | NOUN "kind" => model category : ObjectId := ⟨"fixture.category"⟩ => { explanation := "Head." }
      | PUNCT ","
      | NOUN .appos
        | ADV "namely" .advmod => model specifies : CnLaw.Interpretation.AppositionReading := .specifies => { explanation := "Introducer." }
        | NOUN as forms
          | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
          | CCONJ "and"
          | NOUN "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }

-- A qualified operand belongs to the actual target and a distributive
-- qualification belongs separately to each predicate/member observation.
formalized_article qualifiedEvidenceFixture retained_from .enacted2020 where
  | S qualifiedEvidence source 74 "1"
    | NOUN .nsubj condition qualified
      | NOUN model qualified : ObjectId := ⟨"fixture.qualified"⟩
        | NOUN "type" .compound => model modifier : ObjectId := ⟨"fixture.modifier"⟩ => { explanation := "Modifier." }
        | NOUN "body"
    | VERB
      | AUX "must" .aux => model kind : NKind := .duty => { explanation := "Effect." }
      | VERB "act" as action
  | S qualifiedMembers source 80 "1"
    | NOUN "body" .nsubj => model body : ObjectId := ⟨"fixture.body"⟩ => { explanation := "Actor." }
    | VERB
      | VERB "protect" => model action : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Effect." }
      | NOUN .obj
        | ADJ .adjunction .amod condition qualified, { description := "Shared restriction.", adjunctDistribution := .distributive }
          | ADJ "eligible" => model qualified : ObjectId := ⟨"fixture.eligible"⟩ => { explanation := "Restriction." }
        | NOUN
          | NOUN "A" => model first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
          | CCONJ "and"
          | NOUN "B" .conj => model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }

private def ref (e : Edition) : CnLaw.Edition.Reference :=
  ⟨"fixture-moving-citation", if e == .enacted2020 then "2020-01-01" else "2021-01-01"⟩

-- Independent expected printings. In particular, the two legal sources with
-- identical text but different dates/paragraphs remain different witnesses.
private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let old := e == .enacted2020
  let sources : List (ProvisionId × Nat × String × String) := [
    (movingExample.key `subjectItem,51,if old then "2" else "1","X"),
    (movingExample.key `referringItem,51,"3","XY"),
    (editionRuleFixture.key `laterRule,92,"1","eligibleact"),
    (roleFrameFixture.key `reorderedFrame,55,"1","targetactagent"),
    (roleFrameFixture.key `sharedFrames,81,"1","bodylocalmatterhelpandprotect"),
    (retainedRoleFrameFixture.key `retainedFrame,56,if old then "1" else "2","targetactagent"),
    (nominalModifierFixture.key `qualifiedNominal,59,"1",if old then "anchor" else "anchoralsoqualifiedobject"),
    (nominalModifierFixture.key `composedExport,61,"1","ownerofqualifiedasset"),
    (nominalModifierFixture.key `nestedRetained,62,"1",if old then "anchor" else "anchororganizationofallworkers"),
    (nominalModifierFixture.key `nominalParticle,73,"1","collectiveeconomyof"),
    (inheritedLeafWindowFixture.key `inheritedLeafWindow,63,"1",if old then "oldof" else "newof"),
    (inheritedLeafWindowFixture.key `qualitiesFor,52,"1",if old then "AXY" else "AXYZ"),
    (inheritedLeafWindowFixture.key `namesFor,54,"1",if old then "A" else "AB"),
    (inheritedLeafWindowFixture.key `typedMembers,65,"1",if old then "AB" else "ABC"),
    (inheritedLeafWindowFixture.key `pairsFor,53,"1",if old then "A" else "AWXYZ"),
    (appositionalFixture.key `appositional,67,"1","kind,namelyAandB"),
    (qualifiedEvidenceFixture.key `qualifiedEvidence,74,"1","typebodymustact"),
    (qualifiedEvidenceFixture.key `qualifiedMembers,80,"1","bodyprotecteligibleAandB")]
  let [(_,n,p,q)] := sources.filter (·.1 == id) | none
  return ⟨id,⟨"case","moving-fixture",.ordinary n,[p.toNat?.getD 0]⟩,.paragraph p,
    LawSource.SourceText.inEdition (ref e) (.ordinary n) p q⟩

private def sources := [movingExample,editionRuleFixture,roleFrameFixture,retainedRoleFrameFixture,
  nominalModifierFixture,inheritedLeafWindowFixture,appositionalFixture,qualifiedEvidenceFixture]
private def corpus (id : ProvisionId) (r : CnLaw.Edition.Reference) :=
  pin id (if r == ref .enacted2020 then .enacted2020 else .amended2021)
private def movingArchive := registry (some ∘ ref) corpus pin sources
private def windows := articlePreparedWindows.windowIndex movingExample.domain.editions

private def citationChecks (e : Edition) : Bool := Id.run do
  let .ok db := movingArchive | return false
  let k := movingExample.key `referringItem
  let day := if e == .enacted2020 then 20201231 else 20210101
  let .ok s := select db k (windows.selectionAtLegalDay day) | return false
  let .ok cite := query s `referringItem.cited | return false
  let .ok copy := query s `referringItem.direct | return false
  let .ok link := cite.cursor.resolve `subjectItem.itemTerm | return false
  let .ok wrong := registry (some ∘ ref) corpus pin sources
    (fun id _ _ => if id == k then [(k,`subjectItem.itemTerm)] else []) | return false
  let .ok w := wrong.atEdition k e | return false
  let .ok badUse := query w `referringItem.cited | return false
  let .error .conflict := badUse.cursor.resolve `subjectItem.itemTerm | return false
  let other := if e == .enacted2020 then Edition.amended2021 else Edition.enacted2020
  let .error .wrongSource := cite.cursor.resolveIn `subjectItem.itemTerm db (.unique other (ref other)) | return false
  let .ok missing := registry (some ∘ ref) (fun id r => if id == k then corpus id r else none) pin sources | return false
  let .ok selected := missing.atEdition k e | return false
  let .ok missingAlias := query selected `referringItem.direct | return false
  return s.ref == ref e && link.targetKey == movingExample.key `subjectItem &&
    link.target.record.site.source.provision.paragraph == (if e == .enacted2020 then "2" else "1") &&
    link.origin.spelling == "X" && link.origin.identity == some ⟨"fixture.x"⟩ &&
    copy.cursor.identity == link.origin.identity && missingAlias.cursor.identity.isNone

#guard citationChecks .enacted2020 && citationChecks .amended2021

private def ruleChecks : Bool := Id.run do
  let .ok db := movingArchive | return false
  let key := editionRuleFixture.key `laterRule
  let .error .absent := select db key (windows.selectionAtLegalDay 20201231) | return false
  let .ok later := select db key (windows.selectionAtLegalDay 20210101) | return false
  let .ok root := query later `laterRule | return false
  let .ok word := query later `laterRule.eligibility | return false
  let .ok ruleHit := query later `laterRule.kind | return false
  let .ok plan := interpret root | return false
  -- A different attachment or missing name cannot validate the selected source.
  let wrong := later.record.tree.rows.map fun row =>
    if row.input.isSome then {row with grammar := {row.grammar with dependency := some .obj}} else row
  let missing := later.record.tree.rows.map fun row =>
    if row.names.contains `laterRule.eligibility then {row with names := []} else row
  return word.cursor.spelling == "eligible" && word.cursor.identity == some ⟨"fixture.eligible"⟩ &&
    ruleHit.cursor.modality == some .duty && later.ref == ref .amended2021 &&
    plan.inputs == [`laterRule.eligibility] &&
    [FactStatus.established,.negated,.undetermined].all (fun status =>
      plan.evaluate (fun n => if n == `laterRule.eligibility then status else .negated) == status) &&
    validate later later.record.site later.record.tree.rows &&
    !validate later later.record.site wrong && !validate later later.record.site missing

#guard ruleChecks

private def frameChecks (e : Edition) : Bool := Id.run do
  let .ok db := movingArchive | return false
  for (article, owner) in [(roleFrameFixture,`reorderedFrame),(retainedRoleFrameFixture,`retainedFrame)] do
    let .ok s := db.atEdition (article.key owner) e | return false
    let .ok act := query s (owner ++ `act) | return false
    let .ok p := act.cursor.predication | return false
    let wrong := s.record.tree.rows.map fun row =>
      if row.grammar.dependency == some .obj then {row with grammar := {row.grammar with dependency := some .nsubj}} else row
    unless p.subject.identity == some ⟨"fixture.agent"⟩ && p.object.identity == some ⟨"fixture.target"⟩ &&
      p.predicate.identity == some ⟨"fixture.act"⟩ && !validate s s.record.site wrong do return false
  let .ok s := db.atEdition (roleFrameFixture.key `sharedFrames) e | return false
  let .ok a := query s `sharedFrames.help | return false
  let .ok b := query s `sharedFrames.protect | return false
  let .ok aFrame := a.cursor.predication | return false
  let .ok bFrame := b.cursor.predication | return false
  let .ok target := aFrame.object.attribution | return false
  return aFrame.subject.id == bFrame.subject.id && aFrame.object.id == bFrame.object.id &&
    aFrame.subject.identity == some ⟨"fixture.body"⟩ && target.subject.identity == some ⟨"fixture.matter"⟩ &&
    target.properties.map Cursor.identity == [some ⟨"fixture.local"⟩] &&
    aFrame.predicate.identity == some ⟨"fixture.help"⟩ && bFrame.predicate.identity == some ⟨"fixture.protect"⟩

#guard frameChecks .enacted2020 && frameChecks .amended2021

private def nominalChecks : Bool := Id.run do
  let .ok db := movingArchive | return false
  let .ok early := db.atEdition (nominalModifierFixture.key `qualifiedNominal) .enacted2020 | return false
  unless (query early `qualifiedNominal.qualified).toOption.isNone do return false
  let .ok later := db.atEdition (nominalModifierFixture.key `qualifiedNominal) .amended2021 | return false
  let .ok hit := query later `qualifiedNominal.qualified | return false
  let .ok attribution := hit.cursor.attribution | return false
  unless attribution.subject.identity == some ⟨"fixture.object"⟩ &&
    attribution.properties.map Cursor.identity == [some ⟨"fixture.property"⟩] && !validate early later.record.site later.record.tree.rows do return false
  let .ok s := db.atEdition (nominalModifierFixture.key `composedExport) .enacted2020 | return false
  let .ok outer := query s `composedExport.full | return false
  let .ok attribution := outer.cursor.attribution | return false
  let .ok inner := attribution.subject.attribution | return false
  let .ok exported := s.term `composedExport.qualifiedAsset | return false
  unless attribution.properties.map Cursor.identity == [some ⟨"fixture.owner"⟩] &&
    inner.subject.identity == some ⟨"fixture.asset"⟩ && inner.properties.map Cursor.identity == [some ⟨"fixture.qualification"⟩] &&
    exported.origin.id == attribution.subject.id && exported.spelling == "qualifiedasset" do return false
  let .ok s := db.atEdition (nominalModifierFixture.key `nestedRetained) .enacted2020 | return false
  unless (query s `nestedRetained.group).toOption.isNone do return false
  let .ok s := db.atEdition (nominalModifierFixture.key `nestedRetained) .amended2021 | return false
  let .ok g := query s `nestedRetained.group | return false
  let .ok q := query s `nestedRetained.quantified | return false
  let .ok owner := g.cursor.nominalOwner | return false
  let .ok head := q.cursor.nominalHead | return false
  let .ok det := q.cursor.nominalModifier .det | return false
  unless owner == some ⟨"fixture.organization"⟩ && head.identity == some ⟨"fixture.workers"⟩ &&
    (det.bind Cursor.binding).bind (·.meaning) == some (.quantifier .universal) do return false
  let .ok s := db.atEdition (nominalModifierFixture.key `nominalParticle) .enacted2020 | return false
  let .ok h := query s `nominalParticle.qualified | return false
  let .ok attribution := h.cursor.attribution | return false
  return attribution.subject.identity == some ⟨"fixture.economy"⟩ && attribution.properties.map Cursor.identity == [some ⟨"fixture.collective"⟩]

#guard nominalChecks

private def retainedChecks (e : Edition) : Bool := Id.run do
  let .ok db := movingArchive | return false
  let old := e == .enacted2020
  let .ok s := db.atEdition (inheritedLeafWindowFixture.key `inheritedLeafWindow) e | return false
  unless (query s `inheritedLeafWindow.oldName).toOption.isSome == old &&
    (query s `inheritedLeafWindow.newName).toOption.isSome == !old do return false
  let .ok s := db.atEdition (inheritedLeafWindowFixture.key `namesFor) e | return false
  let .ok a := query s `namesFor.always | return false
  unless a.cursor.spelling == "A" && (query s `namesFor.amendment).toOption.map (·.cursor.spelling) ==
    (if old then none else some "B") do return false
  let .ok s := db.atEdition (inheritedLeafWindowFixture.key `qualitiesFor) e | return false
  let .ok h := query s `qualitiesFor.members | return false
  let some g := h.cursor.coordination | return false
  unless g.members.map Cursor.identity == (if old then [some ⟨"fixture.x"⟩,some ⟨"fixture.y"⟩]
    else [some ⟨"fixture.x"⟩,some ⟨"fixture.y"⟩,some ⟨"fixture.z"⟩]) do return false
  let wrong := s.record.tree.rows.map fun row =>
    if row.names.contains `qualitiesFor.y then {row with grammar := {row.grammar with dependency := none}} else row
  if validate s s.record.site wrong then return false
  let .ok s := db.atEdition (inheritedLeafWindowFixture.key `typedMembers) e | return false
  let .ok h := query s `typedMembers.members | return false
  let some g := h.cursor.projectedGroup | return false
  let magnitudes := g.members.map (fun c => c.binding.bind (·.meaning))
  unless magnitudes == (if old then [some (.quantityMagnitude 1),some (.quantityMagnitude 2)]
    else [some (.quantityMagnitude 1),some (.quantityMagnitude 2),some (.quantityMagnitude 3)]) &&
      h.cursor.spelling == (if old then "AB" else "ABC") &&
      (query s `typedMembers.third).toOption.isSome == !old do return false
  let .ok s := db.atEdition (inheritedLeafWindowFixture.key `pairsFor) e | return false
  if old then return (query s `pairsFor.members).toOption.isNone
  let .ok h := query s `pairsFor.members | return false
  let some g := h.cursor.projectedGroup | return false
  let .ok [first,second] := g.members.mapM Cursor.attribution | return false
  return first.subject.identity == some ⟨"fixture.x"⟩ && first.properties.map Cursor.identity == [some ⟨"fixture.w"⟩] &&
    second.subject.identity == some ⟨"fixture.z"⟩ && second.properties.map Cursor.identity == [some ⟨"fixture.y"⟩]

#guard retainedChecks .enacted2020 && retainedChecks .amended2021

private def attachmentChecks : Bool := Id.run do
  let .ok db := movingArchive | return false
  let .ok s := db.atEdition (appositionalFixture.key `appositional) .enacted2020 | return false
  let .ok h := query s `appositional.category | return false
  let .ok app := h.cursor.apposition | return false
  let some [marker,content] := app.supplement.children | return false
  let some members := content.projectedGroup | return false
  unless app.reading == .specifies && marker.identity.isNone && members.members.map Cursor.identity ==
    [some ⟨"fixture.a"⟩,some ⟨"fixture.b"⟩] do return false
  let wrong := s.record.tree.rows.map fun row =>
    if row.grammar.dependency == some .appos then {row with grammar := {row.grammar with dependency := some .obj}} else row
  if validate s s.record.site wrong then return false
  let .ok s := db.atEdition (qualifiedEvidenceFixture.key `qualifiedEvidence) .enacted2020 | return false
  let .ok h := query s `qualifiedEvidence | return false
  let .ok plan := interpret h | return false
  unless plan.inputs == [`qualifiedEvidence.qualified] && plan.evaluate (fun n =>
    if n == `qualifiedEvidence.modifier then .established else .undetermined) == .undetermined do return false
  let .ok s := db.atEdition (qualifiedEvidenceFixture.key `qualifiedMembers) .enacted2020 | return false
  let .ok a := query s `qualifiedMembers.action | return false
  let .ok frame := a.cursor.predication | return false
  let .ok targets := frame.targets | return false
  let [first,second] := targets | return false
  let facts := fun modifier action member =>
    if modifier.spelling != "eligible" || action.id != a.id then FactStatus.negated
    else if member.id == first.member.id then .established else .undetermined
  return first.member.identity == some ⟨"fixture.a"⟩ && second.member.identity == some ⟨"fixture.b"⟩ &&
    first.modifiers.length == 1 && second.modifiers.length == 1 && first.evaluate .established facts == .established &&
    second.evaluate .established facts == .undetermined && first.evaluate .negated facts == .negated

#guard attachmentChecks

end CnLaw.MovingCitation

namespace ScopeFixture
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
edition_family for registered "fixture-scope" titled "Scope fixture" where
  enacted ("2020-01-01", 20200101)
formalized_article classScopeFixture retained_from .enacted2020 where
  | S scopedFixture source 83 "1"
    | NOUN .all
      | ADP .adjunction condition place
        , { description := "Shared place.", adjunctDistribution := .distributive }
        | ADP "within"
        | NOUN
          | NOUN "place" => model place : ObjectId := ⟨"fixture.place"⟩ => { explanation := "Place." }
        | PART "of", { explanation := "Relation." }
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
private def sharedScopeChecks : Bool := Id.run do
  let key := classScopeFixture.key `scopedFixture
  let some ref := editionFamily.reference? .enacted2020 | return false
  let site : Site := ⟨key,⟨"fixture","digest",83,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref 83 "1" "withinplaceofqualifiedAorqualifiedBorCmustact"⟩
  let .ok db := registry editionFamily.reference? (fun _ _ => some site) (fun _ _ => some site) [classScopeFixture] | return false
  let .ok s := db.atEdition key .enacted2020 | return false
  let .ok root := query s `scopedFixture | return false
  let .ok plan := interpret root | return false
  let ks := [`scopedFixture.place, `scopedFixture.first, `scopedFixture.second, `scopedFixture.third]
  unless plan.inputs == ks do return false
  let statuses : List FactStatus := [.established,.negated,.undetermined]
  return statuses.all fun place => statuses.all fun a => statuses.all fun b => statuses.all fun c =>
    let obs := fun name => ((ks.zip [place,a,b,c]).lookup name).getD .undetermined
    plan.evaluate obs == place.and (a.or (b.or c))
#guard sharedScopeChecks
end ScopeFixture
