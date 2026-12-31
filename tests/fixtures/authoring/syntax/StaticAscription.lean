import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.ControlledPower
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Threshold
import CnLaw.Kernel.Syntax.Tree.Collective

/-! Synthetic same-grammar ascription. The local harness feeds the existing
sentence parser to the data lowering without registering an author command. -/
namespace StaticAscriptionFixture
open Lean CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects

private def domain := Edition.EditionOrdinals.from [false,true]


-- A closed parser-only fixture. The trusted host supplies exactly the
-- synthetic fixture's registered windows; it never elaborates note terms.
local elab "inline_reading_checks% " note:term : term => do
  let (symbols,readings,_) ← Lower.moduleContext note.raw
  let ord ← Lean.Elab.Term.elabTerm (← `(domain)) none
  let (size,ordinal) ← Lower.finiteDomain ord
  let d : Direct.Domain := ⟨"fixture",size,ordinal,symbols,readings,{}⟩
  let result : Array Bool := match Direct.inlineReadingsSpec d note with
  | .error _ => #[false,false,false,false]
  | .ok spec =>
    let common : CnLaw.TemporalValidity.RecordedWindow := .fromDay ⟨.corpus "fixture",1,none⟩
    let context : CnLaw.TemporalValidity.RecordedWindow := .fromDay ⟨.corpus "fixture",2,none⟩
    let window := fun (request : Direct.ReadingWindowRequest) =>
      if request.first == 0 && request.last.isNone then some common else none
    let edition := fun (index : Nat) =>
      if index == 1 then some ((⟨"fixture","new"⟩ : Edition.Reference),context) else none
    let wrongEdition := fun (_ : Nat) => some ((⟨"other","new"⟩ : Edition.Reference),context)
    #[(spec.materialize "fixture" window edition).isOk,
      (spec.materialize "fixture" (fun _ => none) edition).isOk,
      (spec.materialize "fixture" window (fun _ => none)).isOk,
      (spec.materialize "fixture" window wrongEdition).isOk]
  return toExpr result

#guard (inline_reading_checks% {
  alternatives := [
    { key := `general, program := .classification ⟨`term, ⟨"class"⟩⟩ },
    { key := `qualified, program := .refinement ⟨`term, ⟨"class"⟩⟩ ⟨`qualification, ⟨"kind"⟩⟩ },
    { key := `dated, program := .designation ⟨`owner, ⟨"owner"⟩⟩ ⟨"designated"⟩
        [⟨`term, ⟨"class"⟩⟩,⟨`qualification, ⟨"kind"⟩⟩] }],
  preferred := some `qualified, window := .retainedFrom false,
  context := some { term := `contextTerm, edition := true }
}) == #[true,false,false,false]

-- Repeat identity, unknown edition, or unrecognized author code all fail
-- closed rather than acquiring a reading or default source by accident.
#guard (inline_reading_checks% {
  alternatives := [
    { key := `general, program := .classification ⟨`term, ⟨"class"⟩⟩ },
    { key := `general, program := .classification ⟨`other, ⟨"other"⟩⟩ }],
  preferred := some `general, window := .retainedFrom false
}) == #[false,false,false,false]
#guard (inline_reading_checks% {
  alternatives := [
    { key := `a, program := .classification ⟨`term, ⟨"class"⟩⟩ },
    { key := `b, program := .classification ⟨`other, ⟨"other"⟩⟩ }],
  window := .retainedFrom .notRegistered
}) == #[false,false,false,false]
#guard (inline_reading_checks% {
  alternatives := (by exact []),
  window := .retainedFrom false
}) == #[false,false,false,false]
#guard (inline_reading_checks% {
  alternatives := [
    { key := `a, program := .classification ⟨`term, ⟨"class"⟩⟩ },
    { key := `b, program := .designation ⟨`owner, ⟨"owner"⟩⟩ ⟨"uses"⟩ [⟨`term, ⟨"class"⟩⟩] }],
  window := .retainedFrom false
}) == #[false,false,false,false]

local elab "inspect_rows% " item:articleSentenceSpec : term => do
  let s := item.raw
  unless s.isOfKind `CnLaw.Syntax.articleSourceAddressInForce do throwErrorAt s "expected sentence"
  let owner := s[2].getId
  let aliases := if s[7].getArgs.isEmpty then #[] else #[owner ++ s[7][1].getId]
  let (symbols,readings,_) ← Lower.moduleContext s
  let ord ← Lean.Elab.Term.elabTerm (← `(domain)) none
  let (size,ordinal) ← Lower.finiteDomain ord
  let d : Direct.Domain := ⟨"fixture",size,ordinal,symbols,readings,{}⟩
  match Direct.program d owner { names := aliases } (s[8].getArgs.map (fun c => ⟨c⟩)) with
  | .ok plan => return toExpr plan.rows
  | .error msg => throwErrorAt s "{msg}"

local macro "inspect_static% " item:articleSentenceSpec : term =>
  `(changes domain (inspect_rows% $item:articleSentenceSpec))

/- A display-only tail is optional. Compare the complete static grammar,
payload, names, citation links, exact window and label fields, not merely
the quotation or an observed Boolean. True scope annotations remain. -/
private def tailWith := inspect_rows%
  | S tail source 1 "1"
    | NOUN "甲" .nsubj => model subject : ObjectId := ⟨"subject"⟩ =>
        { explanation := "Display only." }
    | VERB
      | VERB "有" => model predicate : NormativeAscription := .ascribes =>
          { explanation := "Display only." }
      | NOUN "乙" retained_from true => use_term source.name as target =>
          { explanation := "Display only." }
      | NOUN "丙" .obj => model first : ObjectId := ⟨"first"⟩ =>
          model second : LegalModel.PositionId := ⟨"position"⟩ =>
            { scopeFacets := [⟨"Context","Retained independently."⟩] }
    | NOUN "丁" => use_term source.other => { explanation := "Display only." }

private def tailWithout := inspect_rows%
  | S tail source 1 "1"
    | NOUN "甲" .nsubj => model subject : ObjectId := ⟨"subject"⟩
    | VERB
      | VERB "有" => model predicate : NormativeAscription := .ascribes
      | NOUN "乙" retained_from true => use_term source.name as target
      | NOUN "丙" .obj => model first : ObjectId := ⟨"first"⟩ =>
          model second : LegalModel.PositionId := ⟨"position"⟩ =>
            { scopeFacets := [⟨"Context","Retained independently."⟩] }
    | NOUN "丁" => use_term source.other

private def completeRows (rows : List Direct.Cell) :=
  rows.map fun r => (r.row,r.window,r.labels,r.requireLabel)

#guard completeRows tailWith == completeRows tailWithout
#guard tailWithout.any (fun r => r.row.grammar.facets == [⟨"Context","Retained independently."⟩])
#guard tailWithout.any (fun r => r.window == some ⟨1,1⟩)
#guard tailWithout.any (fun r => r.row.grammar.references == [.exported `source.name] &&
  r.row.names == [`tail.target])

-- The last model inside two nested phrases may omit its display tail. The
-- lower-indented comma still annotates the enclosing phrase, including its
-- independently typed distribution / scope. Neither one attaches to a leaf.
private def nestedTailWith := inspect_rows%
  | S nested source 1 "1"
    | NOUN .nsubj
      | VERB .adjunction .acl
        | VERB "qualify" => model qualification : ObjectId := ⟨"fixture.qualify"⟩ =>
            { explanation := "Display only." }
        , { adjunctDistribution := .distributive }
      | NOUN "subject" => model subject : ObjectId := ⟨"fixture.subject"⟩ =>
          { explanation := "Display only." }
      , { scopeFacets := [⟨"Context","Independently retained."⟩] }
    | VERB "act" => model action : ObjectId := ⟨"fixture.action"⟩

private def nestedTailWithout := inspect_rows%
  | S nested source 1 "1"
    | NOUN .nsubj
      | VERB .adjunction .acl
        | VERB "qualify" => model qualification : ObjectId := ⟨"fixture.qualify"⟩
        , { adjunctDistribution := .distributive }
      | NOUN "subject" => model subject : ObjectId := ⟨"fixture.subject"⟩
      , { scopeFacets := [⟨"Context","Independently retained."⟩] }
    | VERB "act" => model action : ObjectId := ⟨"fixture.action"⟩

#guard completeRows nestedTailWith == completeRows nestedTailWithout
#guard nestedTailWithout.any (fun r => r.row.grammar.category == .lex .VERB && r.row.grammar.adjunction &&
  r.row.grammar.distribution == .distributive && r.row.names.isEmpty)
#guard nestedTailWithout.any (fun r => r.row.grammar.dependency == some .nsubj &&
  r.row.grammar.facets == [⟨"Context","Independently retained."⟩] && r.row.names.isEmpty)
#guard nestedTailWithout.all (fun r =>
  if r.row.names.contains `nested.qualification || r.row.names.contains `nested.subject then
    r.row.grammar.facets.isEmpty && r.row.grammar.distribution != .distributive else true)


-- The native closed compiler still rejects a nonliteral payload or unknown
-- actual annotation, even though the final display record is no longer required.
local elab "invalid_review_tail% " item:articleSentenceSpec : term => do
  let s := item.raw
  let owner := s[2].getId
  let (symbols,readings,_) ← Lower.moduleContext s
  let ord ← Lean.Elab.Term.elabTerm (← `(domain)) none
  let (size,ordinal) ← Lower.finiteDomain ord
  let d : Direct.Domain := ⟨"fixture",size,ordinal,symbols,readings,{}⟩
  return toExpr (!(Direct.program d owner {} (s[8].getArgs.map fun c => ⟨c⟩)).isOk)

#guard invalid_review_tail%
  | S tail source 1 "1"
    | NOUN "甲" => model arbitrary : ObjectId := (by exact ⟨"x"⟩)

#guard invalid_review_tail%
  | S tail source 1 "1"
    | NOUN "甲" => model subject : ObjectId := ⟨"subject"⟩ =>
        { unknownReviewField := true }

-- Invalid annotation remains invalid when it is correctly attached to the
-- ancestor. The omitted lexical tail must not discard or hide it.
#guard invalid_review_tail%
  | S nested source 1 "1"
    | NOUN .nsubj
      | NOUN "subject" => model subject : ObjectId := ⟨"fixture.subject"⟩
      , { unknownReviewField := true }
    | VERB "act" => model action : ObjectId := ⟨"fixture.action"⟩

#guard invalid_review_tail%
  | S nested source 1 "1"
    | NOUN .nsubj
      | NOUN "subject" => model subject : ObjectId := ⟨"fixture.subject"⟩
      , { scopeFacets := "not a literal typed facet list" }
    | VERB "act" => model action : ObjectId := ⟨"fixture.action"⟩


run_cmd do
  let env ← Lean.getEnv
  for invalid in ["| NOUN \"x\" => model missing : ObjectId :=",
                  "| NOUN \"x\" => use_term source.name as"] do
    if (Lean.Parser.runParserCategory env `articleIndentedLine invalid).isOk then
      throwError "malformed optional tail accepted"

private def table := inspect_static%
  | S sample source 1 "1" model grant
    | NOUN "甲" .nsubj => model member : ObjectId := ⟨"person"⟩ =>
        { explanation := "合成语义标记", scopeFacets := [⟨"参与范围", "仅本次事件"⟩],
          relationSlot := .participant ⟨"holder"⟩ }
    | VERB
      | VERB "有" => model assignment : NormativeAscription := .ascribes => { explanation := "合成语义标记" }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB "乙" => model conduct : ObjectId := ⟨"conduct"⟩ => { explanation := "合成语义标记" }
          , { adjunctDistribution := .distributive }
        | NOUN
          | NOUN "丙" => model first : NKind := .right => { explanation := "合成语义标记" }
          | CCONJ "和", { value := .termAtType sample.assignment }
          | NOUN "丁" .conj => model second : NKind := .duty => { explanation := "合成语义标记" }
    | PUNCT "。" retained_from true

private def key : ProvisionId := ⟨"sample"⟩
private def ref (e : Bool) : Edition.Reference := ⟨"fixture", if e then "new" else "old"⟩
private def site (e : Bool) : Site :=
  ⟨key, ⟨"case", "fixture-digest", 1, [1]⟩, .paragraph "1",
    LawSource.SourceText.inEdition (ref e) 1 "1" (if e then "甲有乙丙和丁。" else "甲有乙丙和丁")⟩

private def check (e : Bool) : Bool := Id.run do
  let .ok timeline := table | return false
  let .ok db := register (some ∘ ref) (fun _ r => some (site (r == ref true)))
    [⟨key, Thunk.mk fun _ => .ok timeline, Except.ok ∘ site⟩] | return false
  let .ok s := select db key (.unique e (ref e)) | return false
  let .ok hit := query s `sample.grant | return false
  let some positions := hit.cursor.ascriptions | return false
  let .ok word := query s `sample.conduct | return false
  let [one, _] := positions | return false
  let holder := one.holder.node.row.grammar
  return holder.facets == [⟨"参与范围", "仅本次事件"⟩] &&
    holder.slot == some (.participant ⟨"holder"⟩) &&
    s.record.tree.index.nodes.any (fun node => node.row.grammar.references == [.termAtType `sample.assignment]) &&
    positions.map (·.kind) == [.right,.duty] &&
    positions.all (fun p => p.holder.identity == some ⟨"person"⟩ &&
      p.modifiers.map (·.identity) == [some ⟨"conduct"⟩]) &&
    (evidence word).first == 2 && (evidence word).site == site e &&
    (evidence hit).stop == (if e then 7 else 6)

#guard check false
#guard check true

/-- A nominal and a verbal activity share a single normative head.
The head can supply a duty just as it supplies a right. -/
private def contents := inspect_static%
  | S sample source 1 "1"
    | NOUN "甲" .nsubj => model owner : ObjectId := ⟨"holder"⟩ => { explanation := "合成语义标记" }
    | VERB
      | VERB "有" => model predicate : NormativeAscription := .ascribes => { explanation := "合成语义标记" }
      | NOUN .obj
        | VERB .adjunction .acl
          | NOUN "乙" => model first : ObjectId := ⟨"one"⟩ =>
              model firstPosition : LegalModel.PositionId := ⟨"one.duty"⟩ => { explanation := "合成语义标记" }
          | CCONJ "和"
          | VERB "丙" .conj => model second : ObjectId := ⟨"two"⟩ =>
              model secondPosition : LegalModel.PositionId := ⟨"two.duty"⟩ => { explanation := "合成语义标记" }
          | PART "的"
        | NOUN "职责" => model duty : NKind := .duty => { explanation := "合成语义标记", value := .termAtType sample }

private def checkContents (e : Bool) : Bool := Id.run do
  let .ok timeline := contents | return false
  let pin := fun x => { site x with
    source := LawSource.SourceText.inEdition (ref x) 1 "1" "甲有乙和丙的职责" }
  let .ok db := register (some ∘ ref) (fun _ r => some (pin (r == ref true)))
    [⟨key, Thunk.mk fun _ => .ok timeline, Except.ok ∘ pin⟩] | return false
  let .ok s := select db key (.unique e (ref e)) | return false
  let .ok root := query s `sample | return false
  let some [a,b] := root.cursor.ascriptions | return false
  let some x := a.content | return false
  let some y := b.content | return false
  return a.kind == .duty && b.kind == .duty && a.nominal.id == b.nominal.id &&
    a.nominal.typedTarget.toOption.map Cursor.id == some root.id &&
    x.occurrence.id != y.occurrence.id && x.identity.key == "one.duty" &&
    y.identity.key == "two.duty" && x.action.key == "one" && y.action.key == "two"

#guard checkContents false && checkContents true

private def targetKey : ProvisionId := ⟨"target"⟩
private def printed (identity : ProvisionId) (e : Bool) : Site :=
  let number : ArticleId := if identity == targetKey then 2 else 1
  ⟨identity, ⟨"case", "fixture-digest", number, [1]⟩, .paragraph "1",
    LawSource.SourceText.inEdition (ref e) number "1" "甲甲"⟩

private def termPlan (duplicate : Bool) : List (TimedRow Label Bindings) :=
  let word : Row Label Bindings := {shape := .token "甲", grammar := {category := .lex .NOUN}}
  let term := { word with exports := [`source.term] }
  let root : Row Label Bindings := {shape := .branch 3, grammar := {category := .S}}
  [⟨word, some ⟨1,1⟩, [], false⟩, ⟨term, none, [], false⟩,
    ⟨if duplicate then term else word, some ⟨0,0⟩, [], false⟩, ⟨root, none, [], false⟩]

private def citePlan : List (TimedRow Label Bindings) :=
  [⟨{ shape := .token "甲甲", grammar := {category := .lex .NOUN, references := [.exported `short]},
      names := [`citing] }, none, [], false⟩]

private def checkLink (e duplicate : Bool) : Bool := Id.run do
  let entries : List (Entry Bool Label Bindings) :=
    [⟨key, Thunk.mk fun _ => changes domain citePlan, Except.ok ∘ printed key⟩,
     ⟨targetKey, Thunk.mk fun _ => changes domain (termPlan duplicate), Except.ok ∘ printed targetKey⟩]
  let .ok db := register (some ∘ ref) (fun id r => some (printed id (r == ref true))) entries
    (fun id _ name => if id == key && name == `short then [(targetKey,`source.term)] else [])
    | return false
  let .ok s := select db key (.unique e (ref e)) | return false
  let .ok hit := query s `citing | return false
  let .error .wrongSource := hit.cursor.resolve `notDeclared | return false
  match hit.cursor.resolve `short with
  | .error .conflict => return duplicate && !e
  | .error _ => return false
  | .ok link =>
    return (!duplicate || e) && link.origin.node.first == (if e then 1 else 0) &&
      link.target.record.site == printed targetKey e && (evidence hit).site == printed key e

#guard checkLink false false
#guard checkLink true false
#guard checkLink false true
#guard checkLink true true
#print axioms CnLaw.Syntax.Static.Reference.exact

private def readings := inspect_static%
  | S alternatives source 1 "1"
    | NOUN "甲" => model first : ObjectId := ⟨"first"⟩ => { explanation := "前项" }
    | NOUN "乙" => model second : ObjectId := ⟨"second"⟩ => { explanation := "后项" }
    | PRON "其" as pronoun,
        { referentReadings := [
            ⟨none, [`alternatives.second], "就近回指"⟩,
            ⟨some `wide, [`alternatives.first, `alternatives.second], "合并指称"⟩,
            ⟨some `duplicate, [`alternatives.first, `alternatives.first], "重复目标"⟩,
            ⟨some `self, [`alternatives.pronoun], "循环目标"⟩] }

private def checkReadings : Bool := Id.run do
  let here := { site false with source := LawSource.SourceText.inEdition (ref false) 1 "1" "甲乙其" }
  let .ok db := register (some ∘ ref) (fun _ _ => some here)
    [⟨key, Thunk.mk fun _ => readings, fun _ => .ok here⟩] | return false
  let .ok s := select db key (.unique false (ref false)) | return false
  let .ok hit := query s `alternatives.pronoun | return false
  let .ok [single] := hit.cursor.referents none | return false
  let .ok [a,b] := hit.cursor.referents (some `wide) | return false
  let .error .missingField := hit.cursor.referents (some `unlisted) | return false
  let .error .conflict := hit.cursor.referents (some `duplicate) | return false
  let .error .wrongSource := hit.cursor.referents (some `self) | return false
  return a.identity == some ⟨"first"⟩ && b.identity == some ⟨"second"⟩ &&
    single.id == b.id && a.id != b.id

#guard checkReadings

private def moving := inspect_static%
  | S events source 1 "1"
    | NOUN .any source "1[1].1" retained_from false through false
      source "1[1].2" retained_from true condition
      | NOUN "甲" as first
      | CCONJ "或"
      | NOUN "乙" .conj as second
    | VERB category NOUN .appos retained_from true
      | VERB "丙"

private def checkEvents : Bool := Id.run do
  let .ok table := moving | return false
  let .ok before := table.treeAt false | return false
  let .ok after := table.treeAt true | return false
  let [a,c,b,p,v,h,_] := before.rows | return false
  let [_,_,_,q,_,k,_] := after.rows | return false
  return a.input == some `events.first && b.input == some `events.second &&
    c.input.isNone && v.input.isNone && p.group == some .any &&
    p.grammar.address == LawSource.ArticlePosition.parse? "1[1].1" &&
    q.grammar.address == LawSource.ArticlePosition.parse? "1[1].2" &&
    h.grammar.dependency.isNone && k.grammar.dependency == some .appos

#guard checkEvents

private def articleOrdinals := domain
private structure Family where
  instrument : String
private structure PreparedInput where
  family : Family
private def articlePreparedWindows : PreparedInput := ⟨⟨"fixture"⟩⟩

formalized_article shifted retained_from false
  source 7 retained_from false through false
  source 8 retained_from true where
  | S same source "1" retained_from false through false
      source "2" retained_from true
    | NOUN "甲"
  | S late source "2" ({ conclusion := "限定", scopeNote := "仅后版" }) inserted_from true
    | NOUN "甲"

formalized_article marked retained_from false where
  | S grant source 7 "1" model kind : NKind := .right
    | NOUN "甲"

private def pinned (id : ProvisionId) (e : Bool) : Site :=
  let n : ArticleId := if e then 8 else 7
  let p := if e then "2" else "1"
  ⟨id, ⟨"case","fixture-digest", n, [if e then 2 else 1, if id == shifted.key `late then 2 else 1]⟩,
    .paragraph p, LawSource.SourceText.inEdition (ref e) n p "甲"⟩

private def checkArticle : Bool := Id.run do
  let corpus := fun id r => some (pinned id (r == ref true))
  let .ok db := registry (some ∘ ref) corpus (fun id e => some (pinned id e)) [shifted,marked] | return false
  let .ok _ := select db (shifted.key `same) (.unique false (ref false)) | return false
  let .ok _ := select db (shifted.key `same) (.unique true (ref true)) | return false
  let .error .absent := select db (shifted.key `late) (.unique false (ref false)) | return false
  let .ok _ := select db (shifted.key `late) (.unique true (ref true)) | return false
  let .ok s := select db (marked.key `grant) (.unique false (ref false)) | return false
  let .ok hit := query s `grant.kind | return false
  let .error .wrongSource := select db (marked.key `grant) (.unique true (ref true)) | return false
  let .ok swapped := registry (some ∘ ref) corpus
    (fun id e => some {pinned id e with position := (pinned (shifted.key `late) e).position}) [shifted]
    | return false
  let .error .wrongSource := select swapped (shifted.key `same) (.unique true (ref true)) | return false
  return hit.cursor.modality == some .right

#guard checkArticle

formalized_article sharing retained_from false where
  | S earlier source 7 "1" retained_from false through false
    | NOUN "甲" => model subject : ObjectId := ⟨"stable"⟩ => { explanation := "测试对象" }
  | S later source 8 "2" inserted_from true
    | NOUN "甲" => model subject := earlier.subject => { explanation := "复用身份" }

formalized_article cyclic retained_from false where
  | S cycle source 7 "1"
    | NOUN "甲" => model actor := cycle.actor => { explanation := "循环引用" }

private def checkSharedModel : Bool := Id.run do
  let corpus := fun id r => some (pinned id (r == ref true))
  let .ok db := registry (some ∘ ref) corpus (fun id e => some (pinned id e)) [sharing,cyclic] | return false
  let .error .absent := select db (sharing.key `earlier) (.unique true (ref true)) | return false
  let .ok s := select db (sharing.key `later) (.unique true (ref true)) | return false
  let .ok hit := query s `later.subject | return false
  let .ok loop := select db (cyclic.key `cycle) (.unique false (ref false)) | return false
  let .ok bad := query loop `cycle.actor | return false
  let .error .conflict := bad.cursor.bound | return false
  return hit.cursor.identity == some ⟨"stable"⟩ && (evidence hit).site.identity == sharing.key `later

#guard checkSharedModel

private def checkInstruments : Bool := Id.run do
  let foreign := {marked with instrument := "other"}
  let id := foreign.key `grant
  if id == marked.key `grant then return false
  let corpus := fun k r => some (pinned k (r == ref true))
  let pin := fun k e => some (pinned k e)
  let .error .wrongSource := registry (some ∘ ref) corpus pin [marked,foreign] | return false
  let .ok db := registry (some ∘ ref) corpus pin [foreign] | return false
  let .error .wrongSource := select db id (.unique false (ref false)) | return false
  return true

#guard checkInstruments

private def roster : Readings :=
  { alternatives :=
      [{key := `plain, program := .classification ⟨`ambiguous.category, ⟨"fixture.class"⟩⟩},
       {key := `dated, program := .classification ⟨`ambiguous.category, ⟨"fixture.class"⟩⟩},
       {key := `qualified, program := .classification ⟨`ambiguous.category, ⟨"fixture.class"⟩⟩}]
    preferred := some `qualified
    window := CnLaw.TemporalValidity.RecordedWindow.fromDay ⟨.corpus "fixture", 0, none⟩ }

/-- A raw canonical candidate uses the same exact applicability window.
This synthetic query deliberately supplies no observed facts; its timing
test is not a legal judgment. -/
private def timedAlternative : ReadingAlternative :=
  {key := `timed, program := .classification ⟨`ambiguous.category,⟨"fixture.class"⟩⟩}

private def timedRoster : Readings :=
  { roster with
    alternatives := timedAlternative :: roster.alternatives
    window := ⟨"fixture-ticks",
      ⟨.corpus "fixture",.timed 20260101 9 .hour,
        some (.timed 20260101 15 .hour,.superseded)⟩⟩ }

private def preciseClock : TemporalValidity.EditionClock (TemporalValidity.Day × Nat) :=
  { legalDay := Prod.fst
    boundaryAt? := fun basis point =>
      if basis == "fixture-ticks" then some (.timed point.1 point.2 .minute) else none }

private def dateOnlyObservation : TemporalValidity.EditionClock (TemporalValidity.Day × Nat) :=
  { legalDay := Prod.fst
    boundaryAt? := fun basis point =>
      if basis == "fixture-ticks" then some (.date point.1) else none }

private def timedFacts (clock : TemporalValidity.EditionClock (TemporalValidity.Day × Nat)) :
    ClassificationQuery (TemporalValidity.Day × Nat) :=
  { instant := (20260101,9), clock, object := ⟨"fixture.case"⟩
    classification := ⟨fun _ _ => [],fun _ _ _ => [],fun _ _ => false⟩
    observed := fun _ _ => False
    selectedAt := fun _ _ => none
    facts := [] }

private def timedCandidateScope : Prop :=
  match timedRoster.candidate? none (TemporalValidity.Day × Nat) timedAlternative with
  | none => False
  | some c =>
    c.applies (timedFacts preciseClock) (20260101,9) ∧
    c.applies (timedFacts preciseClock) (20260101,14) ∧
    ¬ c.applies (timedFacts preciseClock) (20260101,8) ∧
    ¬ c.applies (timedFacts preciseClock) (20260101,15) ∧
    ¬ c.applies (timedFacts dateOnlyObservation) (20260101,9) ∧
    ¬ c.applies (timedFacts {legalDay := Prod.fst}) (20260101,9)

example : timedCandidateScope := by
  -- Definitional reduction must produce the actual candidate's window;
  -- a missing candidate or any changed applicability makes this goal fail.
  change timedRoster.window.inForceAt preciseClock (20260101,9) ∧
    timedRoster.window.inForceAt preciseClock (20260101,14) ∧
    ¬ timedRoster.window.inForceAt preciseClock (20260101,8) ∧
    ¬ timedRoster.window.inForceAt preciseClock (20260101,15) ∧
    ¬ timedRoster.window.inForceAt dateOnlyObservation (20260101,9) ∧
    ¬ timedRoster.window.inForceAt
      ({legalDay := Prod.fst} : TemporalValidity.EditionClock (TemporalValidity.Day × Nat)) (20260101,9)
  unfold TemporalValidity.RecordedWindow.inForceAt
  decide

formalized_article competing retained_from false where
  | S ambiguous source 7 "1"
    | NOUN "甲" as category, { interpretations := roster }

private def candidate (key : Lean.Name) (test : Bool → Bool → Bool) :
    NodeCompetition.Candidate Bool Bool Bool :=
  ⟨key, fun _ _ => True, fun f t answer => answer = test f t,
    fun _ _ _ _ h g => h.trans g.symm⟩

private def choices := #[candidate `plain (fun _ _ => true),
  candidate `dated (fun _ t => t), candidate `qualified (fun f _ => f)]

private def comparisons : Array (NodeCompetition.Certificate choices) :=
  #[NodeCompetition.Certificate.opposite ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      true false true trivial trivial rfl rfl,
    NodeCompetition.Certificate.opposite ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      false true true trivial trivial rfl rfl,
    NodeCompetition.Certificate.opposite ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
      true false false trivial trivial rfl rfl]

#guard !(NodeCompetition.missingPairs (NodeCompetition.coverage choices comparisons.pop)).isEmpty

private def checkCompetition : Bool := Id.run do
  let corpus := fun id r => some (pinned id (r == ref true))
  let .ok db := registry (some ∘ ref) corpus (fun id e => some (pinned id e)) [competing] | return false
  let .ok s := select db (competing.key `ambiguous) (.unique false (ref false)) | return false
  let .ok hit := query s `ambiguous.category | return false
  let .ok anchor := hit.cursor.readingAnchor | return false
  let .error _ := roster.authenticate hit.cursor false | return false
  return anchor.id == hit.id && roster.valid &&
    (roster.candidates none Bool).size == 3 &&
    !(NodeCompetition.missingPairs (NodeCompetition.coverage choices comparisons.pop)).isEmpty

#guard checkCompetition


/-- Same domain, same names, opposite constant answers: a hypothetical
mathematical comparison still cannot authenticate the actual tree spec. -/
private def forgedCandidate (key : Lean.Name) (test : Bool → Bool) :
    NodeCompetition.Candidate (ClassificationQuery Bool) Bool Bool :=
  ⟨key, fun _ _ => True, fun _ t answer => answer = test t,
    fun _ _ _ _ h g => h.trans g.symm⟩

private def forgedChoices :=
  #[forgedCandidate `plain (fun _ => true), forgedCandidate `dated id,
    forgedCandidate `qualified not]

private def forgedCertificates (q : ClassificationQuery Bool) :
    Array (NodeCompetition.Certificate forgedChoices) :=
  #[NodeCompetition.Certificate.opposite ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      q false true trivial trivial rfl rfl,
    NodeCompetition.Certificate.opposite ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      q true true trivial trivial rfl rfl,
    NodeCompetition.Certificate.opposite ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
      q false false trivial trivial rfl rfl]

example {db : Registry Bool} {key : ProvisionId} {s : Selected db key}
    (_origin : Cursor s) (_q : ClassificationQuery Bool) : True := by
  fail_if_success
    have forged : Array (NodeCompetition.Certificate (roster.candidates none Bool)) :=
      forgedCertificates _q
  trivial

formalized_article attributed retained_from false where
  | S predication source 7 "1"
    | NOUN model qualification : SourceOperation := (.attribution (some 1))
      | NOUN "甲" .nmod => model feature : ObjectId := ⟨"property"⟩ => { explanation := "限定" }
      | NOUN "乙" => model owner : ObjectId := ⟨"subject"⟩ => { explanation := "对象" }
    | NOUN model indirect := localName
      | NOUN "丙" as localName
    | NOUN model bad := localName
      | NOUN "丁"

private def checkLocal : Bool := Id.run do
  let key := attributed.key `predication
  let site := {pinned key false with source := LawSource.SourceText.inEdition (ref false) 7 "1" "甲乙丙丁"}
  let .ok db := registry (some ∘ ref) (fun _ _ => some site) (fun _ _ => some site) [attributed] | return false
  let .ok s := select db key (.unique false (ref false)) | return false
  let .ok c := query s `predication.qualification | return false
  let .ok p := query s `predication.feature | return false
  let .ok o := query s `predication.owner | return false
  let .ok right := query s `predication.indirect | return false
  let .ok wrong := query s `predication.bad | return false
  let .ok child := right.cursor.descendant `predication.indirect | return false
  let .error .wrongSource := wrong.cursor.descendant `predication.bad | return false
  let .error .incompatibleEffects := rule o | return false
  let .ok result := c.cursor.attribution | return false
  let [property] := result.properties | return false
  let matchesRoles := fun (holder feature : Cursor s) =>
    result.subject.id == holder.id && property.id == feature.id
  return matchesRoles o.cursor p.cursor && !matchesRoles p.cursor o.cursor && !matchesRoles o.cursor child &&
    result.subject.identity == some ⟨"subject"⟩ && property.identity == some ⟨"property"⟩

#guard checkLocal

formalized_article transfer retained_from false where
  | S grant source 7 "1"
    | NOUN "甲" => use_term other.word as actor => { explanation := "跨法引用" }

formalized_article destinationData retained_from false where
  | S grant source 7 "1"
    | NOUN "甲" export_term word => model actor : ObjectId := ⟨"otherIdentity"⟩ =>
        { explanation := "独立法源" }

private def checkCrossInstrument : Bool := Id.run do
  let destination := {destinationData with name := transfer.name, instrument := "other"}
  let id := transfer.key `grant
  let target := destination.key `grant
  if id == target then return false
  let .ok db := registry (some ∘ ref) (fun k _ => some (pinned k false))
    (fun k _ => some (pinned k false)) [transfer]
    (fun k _ n => if k == id && n == `other.word then [(target,`grant.word)] else []) | return false
  let .ok s := select db id (.unique false (ref false)) | return false
  let .ok hit := query s `grant.actor | return false
  let other : Edition.Reference := ⟨"other", "independent"⟩
  let site := {pinned target false with source := LawSource.SourceText.inEdition other 7 "1" "甲"}
  let .ok dest := registry (fun _ => some other) (fun _ _ => some site) (fun _ _ => some site)
    [destination] | return false
  let .error .absent := hit.cursor.resolve `other.word | return false
  let .error .wrongSource := hit.cursor.resolveIn `other.word dest (.unique false (ref false)) | return false
  let .error .conflict := hit.cursor.resolveIn `other.word dest .conflictingVersions | return false
  let .ok link := hit.cursor.resolveIn `other.word dest (.unique false other) | return false
  return link.origin.identity == some ⟨"otherIdentity"⟩ && link.target.ref == other &&
    link.target.record.site.identity == target && (evidence hit).site.identity == id

#guard checkCrossInstrument

formalized_article reuse retained_from false where
  | S definition source 7 "1"
    | NOUN "甲" => model system : ObjectId := ⟨"classification"⟩ => { explanation := "体系" }
    | NOUN "乙" => model kind : ObjectId := ⟨"class"⟩ => { explanation := "类别" }
  | S uses source 7 "2"
    | NOUN "甲" => model kind : ObjectId := definition.kind => { explanation := "同一身份" }
    | NOUN "乙" => model particular : ObjectRef := (.object StaticAscriptionFixture.definition.kind) =>
        { explanation := "特指" }
    | NOUN "丙" => model group : (ObjectRef) := (.category definition.system definition.kind) =>
        { explanation := "分类" }
    | NOUN "丁" => model invalid : ObjectId := uses.group => { explanation := "保留分类身份，不得充当个体" }
    | NOUN "戊" => model explicitIndividual : ObjectRef := (.object uses.group) =>
        { explanation := "拒绝分类充当个体" }

private def checkAliasViews : Bool := Id.run do
  let defKey := reuse.key `definition
  let id := reuse.key `uses
  let defSite := {pinned defKey false with source := LawSource.SourceText.inEdition (ref false) 7 "1" "甲乙"}
  let usePin := pinned id false
  let usePosition : TextPosition := {usePin.position with path := [2,1]}
  let site : Site := ⟨id, usePosition, .paragraph "2",
    LawSource.SourceText.inEdition (ref false) 7 "2" "甲乙丙丁戊"⟩
  let pin := fun (key : ProvisionId) (e : Bool) => if e then none else if key == defKey then some defSite
    else if key == id then some site else none
  let corpus := fun (key : ProvisionId) (r : Edition.Reference) => if r == ref false then pin key false else none
  let .ok db := registry (some ∘ ref) corpus pin [reuse] | return false
  let .ok definitionSite := select db defKey (.unique false (ref false)) | return false
  let .ok definedKind := query definitionSite `definition.kind | return false
  let .ok definedSystem := query definitionSite `definition.system | return false
  let .ok s := select db id (.unique false (ref false)) | return false
  let .ok kind := query s `uses.kind | return false
  let .ok obj := query s `uses.particular | return false
  let .ok group := query s `uses.group | return false
  let .ok invalid := query s `uses.invalid | return false
  let .ok explicit := query s `uses.explicitIndividual | return false
  let .error .missingEvidence := invalid.cursor.objectId | return false
  let .error .wrongSource := explicit.cursor.bound | return false
  return definitionSite.record.site == defSite && s.record.site == site &&
    definedSystem.cursor.identity == some ⟨"classification"⟩ &&
    definedKind.cursor.identity == some ⟨"class"⟩ &&
    kind.cursor.identity == some ⟨"class"⟩ &&
    (obj.cursor.binding.bind (·.referent)) == some (.object ⟨"class"⟩) &&
    (group.cursor.binding.bind (·.referent)) == some (.category ⟨"classification"⟩ ⟨"class"⟩) &&
    invalid.cursor.identity == some ⟨"class"⟩ &&
    invalid.cursor.objectReference.toOption == some (.category ⟨"classification"⟩ ⟨"class"⟩)

#guard checkAliasViews

formalized_article future retained_from true where
  | S numbered source 8 "2"
    | NOUN source "2[1].1" retained_from true through true
        source "2[1].2" retained_from false through false
      | NOUN "甲"

private def checkLife : Bool := Id.run do
  let [sentence] := future.sentences | return false
  let .ok cuts := future.plan sentence | return false
  let .error .absent := cuts.treeAt false | return false
  let .ok _ := cuts.treeAt true | return false
  let .ok _ := cuts.audit | return false
  let [word,phrase,root] := sentence.rows | return false
  let missing := {phrase with labels := []}
  let .ok bad := future.plan {sentence with rows := [word,missing,root]} | return false
  let .error .missingEvidence := bad.audit | return false
  return true

#guard checkLife

formalized_article operands retained_from false where
  | S policy source 7 "1"
    | NOUN .nsubj condition actor
      | NOUN "甲" as actor
    | VERB .all through false
      | VERB
        | VERB "乙" as first
        | NOUN "丙" .obj as object
      | CCONJ "和"
      | VERB .conj
        | ADV "丁" .advmod as degree
        | VERB "戊" as second
    | NOUN .any
      | NOUN condition left
        | NOUN "己" as left
      | CCONJ "或"
      | NOUN .conj condition right
        | NOUN "庚" as right

private def checkDefault (e : Bool) : Bool := Id.run do
  let id := operands.key `policy
  let site := {pinned id false with source := LawSource.SourceText.inEdition (ref e) 7 "1" (if e then "甲己或庚" else "甲乙丙和丁戊己或庚")}
  let .ok db := registry (some ∘ ref) (fun _ _ => some site) (fun _ _ => some site) [operands] | return false
  let .ok selected := select db id (.unique e (ref e)) | return false
  let .ok hit := query selected `policy | return false
  let .ok result := interpret hit | return false
  let before := if e then [] else [`policy.first,`policy.second]
  let facts : Facts := fun k => if k == `policy.second then .undetermined
    else if k == `policy.left then .negated else .established
  return result.inputs == [`policy.actor] ++ before ++ [`policy.left,`policy.right] &&
    result.evaluate facts == (if e then .established else .undetermined)

#guard checkDefault false
#guard checkDefault true

formalized_article instructions retained_from false where
  | S verify source 7 "1"
    | NOUN "甲" => model matchKey : SourceOperation := .sameObject => { explanation := "同一对象" }
    | VERB "乙" => model conjunction : SourceOperation := .conjunction => { explanation := "同时具备" }
    | NOUN model legal : SourceOperation := .inProvision
      | NOUN .adjunction
        | NOUN "丙" .nmod => model law : ObjectId := ⟨"law"⟩ => { explanation := "法源" }
        | NOUN "丁" => model text : ObjectId := ⟨"provision"⟩ => { explanation := "规定" }
      | NOUN "戊" => model scope : ObjectId := ⟨"range"⟩ => { explanation := "范围" }
    | NOUN "己" => model listKind : SourceOperation := .exactOfficeHolders => { explanation := "封闭列举" }
    | NOUN as seats
      | NOUN source "1[1].1"
        | NOUN
          | NOUN .adjunction .nmod
            | PROPN "庚" => model owner : ObjectId := ⟨"owner"⟩ => { explanation := "所属" }
            , { adjunctDistribution := .distributive }
          | NOUN
            | NOUN "辛" => model first : ObjectId := ⟨"one"⟩ => { explanation := "职位" }
            | PUNCT "、"
            | NOUN "壬" .conj => model next : ObjectId := ⟨"two"⟩ => { explanation := "职位" }

private def checkInstructions : Bool := Id.run do
  let id := instructions.key `verify
  let site := {pinned id false with source := LawSource.SourceText.inEdition (ref false) 7 "1" "甲乙丙丁戊己庚辛、壬"}
  let .ok db := registry (some ∘ ref) (fun _ _ => some site) (fun _ _ => some site) [instructions]
    | return false
  let .ok s := select db id (.unique false (ref false)) | return false
  let .ok who := query s `verify.matchKey | return false
  let .ok conj := query s `verify.conjunction | return false
  let .ok controls := query s `verify.legal | return false
  let .ok scope := controls.cursor.provisionScope | return false
  let .ok .established := scope.evaluate (fun law clause span =>
    .ofBool (law == ⟨"law"⟩ && clause == ⟨"provision"⟩ && span == ⟨"range"⟩)) | return false
  let .ok .undetermined := who.cursor.sameObject none (some ⟨"x"⟩) | return false
  let .ok .negated := who.cursor.sameObject (some ⟨"x"⟩) (some ⟨"y"⟩) | return false
  let .ok .negated := conj.cursor.combineFacts [.undetermined,.negated] | return false
  let .error .invalidTree := conj.cursor.combineFacts [] | return false
  let .ok kind := query s `verify.listKind | return false
  let .ok group := query s `verify.seats | return false
  let .ok [first,second] := kind.cursor.exactOfficeHolders group.cursor | return false
  let .error .wrongSource := kind.cursor.exactOfficeHolders controls.cursor | return false
  return first.owner.id == second.owner.id && first.member.identity == some ⟨"one"⟩ &&
    second.member.identity == some ⟨"two"⟩

#guard checkInstructions

formalized_article tests retained_from false where
  | S motion source 7 "1"
    | NOUN .nmod
      | DET "甲" .det => model base : CnLaw.LegalModel.ScopeQuantifier := .universal => { explanation := "基数" }
    | NOUN
      | NOUN .nmod
        | NUM "乙" => model denominator : Nat := 3 => { explanation := "分母" }
        | PART "丙" .case => model division : VotingThreshold.RatioTokenRole := .division => { explanation := "分数" }
      | NUM "丁" => model numerator : Nat := 2 => { explanation := "分子" }
      | ADV "戊" .advmod => model boundary : VotingThreshold.ThresholdKind := .ge => { explanation := "含本数" }
  | S authority source 7 "2"
    | PROPN "甲" .nsubj as issuer
    | VERB
      | NOUN
        | NOUN "乙" => model power : NKind := .power => { explanation := "赋权" }
      | VERB as items
        | VERB source "2[1].1"
          | VERB .contrast
            | ADP .adjunction .advmod
              | ADP "丙"
            | VERB "丁" as action
          | VERB
            | AUX "戊" .aux => model limit : NKind := .prohibition => { explanation := "限制" }
            | VERB "己" as restricted
        | VERB source "2[1].2"
          | VERB "庚" as anotherAction

private def checkQueries : Bool := Id.run do
  let locate := fun id =>
    let first := id == tests.key `motion
    let p := if first then "1" else "2"
    let q := if first then "甲乙丙丁戊" else "甲乙丙丁戊己庚"
    let site : Site := ⟨id, ⟨"case","fixture-digest",7,[if first then 1 else 2]⟩, .paragraph p,
      LawSource.SourceText.inEdition (ref false) 7 p q⟩
    some site
  let .ok db := registry (some ∘ ref) (fun id _ => locate id) (fun id _ => locate id) [tests] | return false
  let .ok first := select db (tests.key `motion) (.unique false (ref false)) | return false
  let .ok m := query first `motion | return false
  let .ok criterion := m.cursor.ratioCriterion | return false
  let some marker := criterion.populationMarker | return false
  unless criterion.domainHead.isNone && criterion.population == some .whole &&
      criterion.base.node.children == [marker.id] && marker.node.row.grammar.category == .lex .DET &&
      marker.node.row.grammar.dependency == some .det do return false
  let .error .missingField := criterion.domainReference | return false
  let .ok vote := m.cursor.vote | return false
  let .ok .negated := vote.evaluate {total := 120, present := 90, yes := 79} | return false
  let .ok .established := vote.evaluate {total := 120, present := 90, yes := 80} | return false
  let .error .invalidTree := vote.evaluate {total := 120, present := 90, yes := 91} | return false
  let sourceId := tests.key `motion
  for eraseMarker in [false,true] do
    let changed := first.record.tree.rows.zipIdx.map fun (row,i) =>
      if i != marker.id then row else if eraseMarker then {row with value := none}
      else {row with grammar := {row.grammar with dependency := some .amod}}
    let some tree := certify changed | return false
    unless tree.index.text == first.record.tree.index.text && !validate first first.record.site changed do return false
    let replacement : CnLaw.Syntax.Static.Record Label Bindings := ⟨first.record.site,tree⟩
    let alternate (k : ProvisionId) (e : Bool) :
        Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if k == sourceId && e == false then Except.ok replacement else db.record k e
    let altered : Registry Bool := {db with record := alternate}
    let .ok selected := select altered sourceId (.unique false (ref false)) | return false
    let .ok motion := query selected `motion | return false
    unless (motion.cursor.vote).toOption.isNone do return false
  let .ok second := select db (tests.key `authority) (.unique false (ref false)) | return false
  let .ok list := query second `authority.items | return false
  let .ok item := list.cursor.powerItem (.sentence "2" 1 [1]) | return false
  let .ok [firstPower,secondPower] := list.cursor.governedPowers | return false
  let .ok another := list.cursor.powerItem (.sentence "2" 1 [2]) | return false
  let subject := firstPower.subject
  unless subject.isSome && firstPower.item.id == item.item.id &&
      secondPower.item.id == another.item.id && firstPower.item.id != secondPower.item.id &&
      secondPower.subject.map (·.id) == subject.map (·.id) &&
      secondPower.modality.id == firstPower.modality.id do return false
  -- A syntactically shared subject does not invent an identity for either item.
  let some actor := subject | return false
  unless actor.objectId.toOption.isNone do return false
  let .error .wrongSource := item.action `authority.anotherAction | return false
  let .ok _ := another.action `authority.anotherAction | return false
  let .error .missingField := list.cursor.powerItem (.sentence "2" 1 [3]) | return false
  let .error .wrongSource := list.cursor.powerItem (.sentence "1" 1 [1]) | return false
  let .ok x := item.action `authority.action | return false
  let .error .wrongSource := item.action `authority.restricted | return false
  let [qualifier] := x.qualifications | return false
  let [limit] := x.prohibitions | return false
  let .ok .negated := x.evaluate .established (fun _ => .established) | return false
  let .ok .undetermined := x.evaluate .established (fun c =>
    if c.id == limit.id then .negated else if c.id == qualifier.id then .undetermined else .established)
    | return false
  let .ok .established := x.evaluate .established (fun c =>
    if c.id == limit.id then .negated else .established) | return false
  return true

#guard checkQueries

-- The public generic finite roster theorem is independent of any law,
-- cardinality, key or row type. Exercise it using a closed-check contract
-- at arbitrary keys without adding another exported proof API.
example {Key Row : Type} [DecidableEq Row] (keys : List Key)
    (read : Key → Option Row) (expected : Key → Row)
    (checked : keys.all (fun k => decide (read k = some (expected k))) = true) :
    keys.mapM read = some (keys.map expected) := by
  apply mapM_eq_some_of_roster_points
  intro k member
  exact of_decide_eq_true (List.all_eq_true.mp checked k member)

-- A generic proof control, not an extra fixed law. Even an arbitrary row
-- expected to be empty must be present, and a conflicting row must fail.
example {Key Value : Type} [DecidableEq Value] (key : Key) (value : Value) :
    let keys := [key]
    let expected : Key → List Value := fun _ => []
    let read : Key → Option (List Value) := fun _ => some []
    (keys.mapM read = some (keys.map expected)) ∧
      (keys.all (fun k => decide ((none : Option (List Value)) = some (expected k))) = false) ∧
      (keys.all (fun k => decide (some [value] = some (expected k))) = false) := by
  simp

-- A root ratio-only sentence has exactly the actual ratio and population.
-- An independent predicate or competing population cannot donate a scope.
formalized_article ratioScopeControls retained_from false where
  | S extraPredicate source 7 "3"
    | NOUN .nmod
      | DET "甲" .det => model base : CnLaw.LegalModel.ScopeQuantifier := .universal => { explanation := "基数" }
    | NOUN
      | NOUN .nmod
        | NUM "乙" => model denominator : Nat := 3 => { explanation := "分母" }
        | PART "丙" .case => model division : VotingThreshold.RatioTokenRole := .division => { explanation := "分数" }
      | NUM "丁" => model numerator : Nat := 2 => { explanation := "分子" }
      | ADV "戊" .advmod => model boundary : VotingThreshold.ThresholdKind := .ge => { explanation := "含本数" }
    | VERB "己"
  | S extraPopulation source 7 "4"
    | NOUN .nmod
      | DET "甲" .det => model base : CnLaw.LegalModel.ScopeQuantifier := .universal => { explanation := "基数" }
    | NOUN
      | NOUN .nmod
        | NUM "乙" => model denominator : Nat := 3 => { explanation := "分母" }
        | PART "丙" .case => model division : VotingThreshold.RatioTokenRole := .division => { explanation := "分数" }
      | NUM "丁" => model numerator : Nat := 2 => { explanation := "分子" }
      | ADV "戊" .advmod => model boundary : VotingThreshold.ThresholdKind := .ge => { explanation := "含本数" }
    | NOUN "己" .nmod

private def checkRatioScopeControls : Bool := Id.run do
  let locate := fun id =>
    let first := id == ratioScopeControls.key `extraPredicate
    let n := if first then 3 else 4
    let label := toString n
    some (⟨id,⟨"case","fixture-digest",7,[n]⟩,.paragraph label,
      LawSource.SourceText.inEdition (ref false) 7 label "甲乙丙丁戊己"⟩ : Site)
  let .ok db := registry (some ∘ ref) (fun id _ => locate id) (fun id _ => locate id)
      [ratioScopeControls] | return false
  let .ok predicateScope := select db (ratioScopeControls.key `extraPredicate)
      (.unique false (ref false)) | return false
  let .ok predicateHit := query predicateScope `extraPredicate | return false
  let .error .wrongSource := predicateHit.cursor.ratioCriterion | return false
  let .ok populationScope := select db (ratioScopeControls.key `extraPopulation)
      (.unique false (ref false)) | return false
  let .ok populationHit := query populationScope `extraPopulation | return false
  let .error .conflict := populationHit.cursor.ratioCriterion | return false
  return true

#guard checkRatioScopeControls
#print axioms CnLaw.Syntax.Static.Threshold.evaluate_known

formalized_article exports retained_from false where
  | S origin source 7 "1"
    | NOUN through false
      | NOUN export_term term
        | NOUN "甲"
    | NOUN retained_from true
      | NOUN export_term term
        | NOUN "甲"
  | S need source 7 "2"
    | NOUN "甲" => use_term origin.term as copy => { explanation := "相同文字" }

private def checkExport (edition : Bool) : Bool := Id.run do
  let k := exports.key `origin
  let useKey := exports.key `need
  let locate := fun id =>
    let p := if id == k then "1" else "2"
    some (⟨id, ⟨"case","fixture-digest",7,[if id == k then 1 else 2]⟩, .paragraph p,
      LawSource.SourceText.inEdition (ref edition) 7 p "甲"⟩ : Site)
  let .ok db := registry (some ∘ ref) (fun id _ => locate id) (fun id _ => locate id) [exports]
    | return false
  let .ok s := select db useKey (.unique edition (ref edition)) | return false
  let .ok hit := query s `need.copy | return false
  let .ok link := hit.cursor.resolve `origin.term | return false
  let .ok conflict := registry (some ∘ ref) (fun id _ => locate id) (fun id _ => locate id) [exports]
    (fun _ _ _ => [(useKey,`origin.term)]) | return false
  let .ok other := select conflict useKey (.unique edition (ref edition)) | return false
  let .ok wrong := query other `need.copy | return false
  let .error .conflict := wrong.cursor.resolve `origin.term | return false
  return link.targetKey == k && link.origin.node.row.exports == [`origin.term]

#guard checkExport false
#guard checkExport true

private def checkHistory : Bool := Id.run do
  let k := exports.key `origin
  let useKey := exports.key `need
  let locate := fun id edition =>
    let p := if id == k then "1" else "2"
    some (⟨id, ⟨"case","fixture-digest",7,[if id == k then 1 else 2]⟩, .paragraph p,
      LawSource.SourceText.inEdition (ref edition) 7 p "甲"⟩ : Site)
  let corpus := fun id r => locate id (r == ref true)
  let .ok db := registry (some ∘ ref) corpus locate [exports] | return false
  let .ok () := exports.auditHistory db | return false
  let .ok later := registry (some ∘ ref) corpus locate [exports]
    (fun _ edition _ => if edition then [(useKey,`origin.term)] else []) | return false
  let .ok early := select later useKey (.unique false (ref false)) | return false
  let .ok () := early.auditLocal | return false
  let .error .conflict := exports.auditHistory later | return false
  let gap := {db with corpus := fun id r => if r == ref true then none else corpus id r}
  let .ok _ := select gap useKey (.unique false (ref false)) | return false
  let .error .missingEvidence := exports.auditHistory gap | return false
  let edited := {exports with sentences := exports.sentences.map fun (s : Sentence Label Bindings) =>
    {s with rows := s.rows.map fun (timed : TimedRow Label Bindings) =>
      {timed with row := {timed.row with exports := []}}}}
  let .error .wrongSource := edited.auditHistory db | return false
  return true

#guard checkHistory

formalized_article casesInProjection retained_from false where
  | S shared source 7 "1"
    | NOUN .adjunction .nmod as scope
      | NOUN
        | NOUN "甲"
        | CCONJ "和"
        | NOUN "乙" .conj
      | PART "的" .case

private def testCase (edit : List (TimedRow Label Bindings) → List (TimedRow Label Bindings))
    (quote : String) : Option (Option Nat) := do
  let sentences := casesInProjection.sentences.map fun s => {s with rows := edit s.rows}
  let article := {casesInProjection with sentences}
  let key := article.key `shared
  let site := {pinned key false with source := LawSource.SourceText.inEdition (ref false) 7 "1" quote}
  let .ok db := registry (some ∘ ref) (fun _ _ => some site) (fun _ _ => some site) [article] | none
  let .ok s := select db key (.unique false (ref false)) | none
  let .ok hit := query s `shared.scope | none
  return hit.cursor.projectedGroup.map (·.members.length)

#guard testCase id "甲和乙的" == some (some 2)
#guard (testCase (fun rows => rows.map fun t =>
  if t.row.grammar.dependency == some .case then
    {t with row := {t.row with grammar := {t.row.grammar with dependency := some .obj}}}
  else t) "甲和乙的") == some none
#guard (testCase (fun rows => rows.map fun t =>
  if t.row.grammar.dependency == some .case then
    {t with row := {t.row with names := [`shared.extra]}}
  else t) "甲和乙的") == some none
#guard (testCase (fun rows => rows.flatMap fun t =>
  if t.row.grammar.dependency == some .case then [t,t]
  else if t.row.names.contains `shared.scope then [{t with row := {t.row with shape := .branch 3}}]
  else [t]) "甲和乙的的") == some none

formalized_article linked retained_from false where
  | S origin source 8 "1" model frame
    | NOUN "甲" export_term term =>
        model first : ObjectId := ⟨"a"⟩ => { value := .temporalConcept first }
    | NOUN "甲" => model second : ObjectId := ⟨"a"⟩ => { value := .termAtType origin.frame }
  | S need source 8 "2"
    | NOUN "甲" => use_term origin.term as copy => { value := .temporalConcept origin.first }

private def auditLinks (rewrite : Link → Link) : Except Failure Unit := do
  let a := {linked with sentences := linked.sentences.map fun (s : Sentence Label Bindings) =>
    {s with rows := s.rows.map fun (t : TimedRow Label Bindings) =>
      let g := t.row.grammar
      {t with row := {t.row with grammar := {g with references := g.references.map rewrite}}}}}
  let locate := fun id e =>
    let first := id == a.key `origin
    let p := if first then "1" else "2"
    some (⟨id, ⟨"case","fixture-digest",8,[if first then 1 else 2]⟩,.paragraph p,
      LawSource.SourceText.inEdition (ref e) 8 p (if first then "甲甲" else "甲")⟩ : Site)
  let db ← registry (some ∘ ref) (fun id r => locate id (r == ref true)) locate [a]
  a.auditHistory db

#guard (auditLinks id).toOption.isSome
#guard (auditLinks fun l => match l with
  | .termAtType _ => .term `origin.first
  | _ => l).toOption.isSome
#guard (auditLinks fun l => match l with
  | .termAtType _ => .term `origin.missing
  | _ => l).toOption.isNone
#guard (auditLinks fun l => match l with
  | .temporalConcept `origin.first => .term `origin.second
  | _ => l).toOption.isSome
#guard (auditLinks fun l => match l with
  | .temporalConcept `origin.first => .term `other.missing
  | _ => l).toOption.isNone
#guard (auditLinks fun l => match l with
  | .temporalConcept `origin.first => .temporalConcept `origin.second
  | _ => l).toOption.isNone
#guard (auditLinks fun l => match l with
  | .temporalConcept `first => .temporalConcept `second
  | _ => l).toOption.isNone
#guard (auditLinks fun l => match l with
  | .termAtType _ => .termAtType `origin.missing
  | _ => l).toOption.isNone
#guard (auditLinks fun l => match l with
  | .temporalConcept `first => .quantifiedObjects `first
  | _ => l).toOption.isNone

formalized_article groupedMembers retained_from false where
  | S choice source 7 "1"
    | NOUN .any model alternatives
      | NOUN "甲"
      | CCONJ "或", { value := .term choice.alternatives }
      | NOUN "乙" .conj

private def memberFacts : Bool := Id.run do
  let k := groupedMembers.key `choice
  let site := {pinned k false with source := LawSource.SourceText.inEdition (ref false) 7 "1" "甲或乙"}
  let .ok db := registry (some ∘ ref) (fun _ _ => some site) (fun _ _ => some site) [groupedMembers]
    | return false
  let .ok s := select db k (.unique false (ref false)) | return false
  let .ok () := s.auditLocal | return false
  let .ok hit := query s `choice.alternatives | return false
  let some [left, conjunction, right] := hit.cursor.children | return false
  let .ok (.occurrence group) := conjunction.termTarget | return false
  let .error .missingField := left.evaluateMembers (fun _ => .established) | return false
  return group.id == hit.id && [left,right,conjunction].all fun part =>
    let r := group.evaluateMembers (fun m => if m.id == part.id then .established else .negated)
    r.toOption == some (if part.id == conjunction.id then .negated else .established) &&
    (group.evaluateMembers (fun _ => .undetermined)).toOption == some .undetermined

#guard memberFacts

formalized_article nestedScope retained_from false where
  | S rule source 7 "1"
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

/-- A choice plus a common nested requirement. Neither the named agent
nor the consequence is an input to the governing negation. -/
private def nestedPremises : Bool := Id.run do
  let k := nestedScope.key `rule
  let site := {pinned k false with source := LawSource.SourceText.inEdition (ref false) 7 "1" "甲或乙并丙丁戊"}
  let .ok db := registry (some ∘ ref) (fun _ _ => some site) (fun _ _ => some site) [nestedScope]
    | return false
  let .ok s := select db k (.unique false (ref false)) | return false
  let .ok hit := query s `rule | return false
  let .ok plan := interpret hit | return false
  let keys := [`rule.first,`rule.second,`rule.required]
  unless plan.inputs == keys do return false
  let values : List CnLaw.Organization.FactStatus := [.established,.negated,.undetermined]
  return values.all fun a => values.all fun b => values.all fun required =>
    let obs := fun name => ((keys.zip [a,b,required]).lookup name).getD .undetermined
    plan.evaluate obs == ((a.or b).and required).not

#guard nestedPremises

formalized_article movingTerm retained_from false where
  | S origin source 7 "1"
    | NOUN through false
      | NOUN "甲" export_term term => model early : ObjectId := ⟨"old"⟩ => { explanation := "前一版" }
    | NOUN retained_from true
      | NOUN "甲" export_term term => model late : ObjectId := ⟨"new"⟩ => { explanation := "后一版" }
  | S user source 7 "2"
    | NOUN "甲" => use_term origin.term as input => { explanation := "同文不同义" }
    | NOUN "乙" => model copy := user.input => { explanation := "本句借用" }

private def datedAlias (e : Bool) : Bool := Id.run do
  let k := movingTerm.key `user
  let locate := fun id edition =>
    let user := id == k
    let p := if user then "2" else "1"
    some (⟨id,⟨"case","fixture-digest",7,[if user then 2 else 1]⟩,.paragraph p,
      LawSource.SourceText.inEdition (ref edition) 7 p (if user then "甲乙" else "甲")⟩ : Site)
  let corpus := fun id r => locate id (r == ref true)
  let .ok db := registry (some ∘ ref) corpus locate [movingTerm] | return false
  let .ok () := movingTerm.auditHistory db | return false
  let .ok s := select db k (.unique e (ref e)) | return false
  let .ok hit := query s `user.copy | return false
  let .ok gap := registry (some ∘ ref) (fun id r =>
    if id == k then corpus id r else none) locate [movingTerm] | return false
  let .ok bad := select gap k (.unique e (ref e)) | return false
  let .ok copy := query bad `user.copy | return false
  return hit.cursor.identity == some ⟨if e then "new" else "old"⟩ &&
    copy.cursor.identity.isNone

#guard datedAlias false
#guard datedAlias true

/- The same printed word and short declaration in two sources must not
make qualified resolution depend on registration order. -/
namespace First
formalized_article firstSource retained_from false where
  | S common source 7 "1"
    | NOUN "甲" => model actor : ObjectId := ⟨"a"⟩ => { explanation := "第一义" }
end First

namespace Second
formalized_article secondSource retained_from false where
  | S common source 7 "1"
    | NOUN "甲" => model actor : ObjectId := ⟨"b"⟩ => { explanation := "第二义" }
  | S sibling source 7 "1"
    | NOUN "甲" => model actor := common.actor => { explanation := "同一命名空间" }
end Second

formalized_article disambiguate retained_from false where
  | S precise source 7 "1"
    | NOUN "甲" => model actor := First.common.actor => { explanation := "指定第一义" }
  | S unclear source 7 "1"
    | NOUN "甲" => model actor := common.actor => { explanation := "两个来源" }

private def checkScopes (reverse : Bool) : Bool := Id.run do
  let articles := [First.firstSource,Second.secondSource,disambiguate]
  let .ok db := registry (some ∘ ref) (fun id r => some (pinned id (r == ref true)))
      (fun id e => some (pinned id e)) (if reverse then articles.reverse else articles)
    | return false
  let .ok a := select db (disambiguate.key `precise) (.unique false (ref false)) | return false
  let .ok b := select db (Second.secondSource.key `sibling) (.unique false (ref false)) | return false
  let .ok u := select db (disambiguate.key `unclear) (.unique false (ref false)) | return false
  let .ok x := query a `precise.actor | return false
  let .ok y := query b `sibling.actor | return false
  let .ok z := query u `unclear.actor | return false
  let .error .conflict := z.cursor.bound | return false
  return x.cursor.identity == some ⟨"a"⟩ && y.cursor.identity == some ⟨"b"⟩

#guard checkScopes false
#guard checkScopes true

-- Same synthetic wording, different explicit readings. Only the directed
-- complement receives the operator. Its neighbouring clause stays local.
private def complementTemplate := inspect_rows%
  | S modalScope source 1 "1"
    | VERB
      | VERB "甲" => model operatorValue : NKind := .duty => { explanation := "合成模态" }
      | S .ccomp
        | NOUN "乙" .nsubj as actor
        | VERB
          | VERB "丙" as act
          | NOUN "丁" .obj as target
    | S .conj
      | NOUN "戊" .nsubj
      | VERB
        | VERB "己" as unrelated
        | NOUN "庚" .obj

-- Vary the evidence in the test, outside the closed author input.
private def complementRows (reading : NKind) := changes domain (complementTemplate.map fun r =>
  if r.row.names.contains `modalScope.operatorValue then
    { r with row.value := some [Encode.encode `modalScope.operatorValue reading] }
  else r)

private def complementOK (kind : NKind) (governs : Bool) : Bool := (show Option Bool from do
  let here := { site false with source := LawSource.SourceText.inEdition (ref false) 1 "1" "甲乙丙丁戊己庚" }
  let db ← (register (some ∘ ref) (fun _ _ => some here)
    [⟨key, Thunk.mk fun _ => complementRows kind, fun _ => .ok here⟩]).toOption
  let s ← (select db key (.unique false (ref false))).toOption
  let head ← (query s `modalScope.operatorValue).toOption
  let act ← (query s `modalScope.act).toOption
  let other ← (query s `modalScope.unrelated).toOption
  let p ← act.cursor.predication.toOption
  let q ← other.cursor.predication.toOption
  return p.subject.id == (← (query s `modalScope.actor).toOption).id &&
    p.object.id == (← (query s `modalScope.target).toOption).id && q.modal.isNone &&
    p.modality == (if governs then some kind else none) &&
    p.modal.map (·.id) == (if governs then some head.id else none)
  ).getD false

#guard [NKind.duty,.permission,.prohibition,.power,.right].all (complementOK · true)
#guard [NKind.definition,.purpose,.exemption,.penalty,.effect,.procedure,.other].all (complementOK · false)

formalized_article wrappedException retained_from false where
  | S defaultRule source 7 "1"
    | NOUN condition base
      | NOUN "甲" as base
    | ADP .adjunction .exception
      | ADP "除"
      | S
        | VERB condition excluded
          | VERB "乙" as excluded
      | ADP "外"

private def exceptionScope : Bool := Id.run do
  let id := wrappedException.key `defaultRule
  let site := {pinned id false with source := LawSource.SourceText.inEdition (ref false) 7 "1" "甲除乙外"}
  let .ok db := registry (some ∘ ref) (fun _ _ => some site) (fun _ _ => some site)
    [wrappedException] | return false
  let .ok selected := select db id (.unique false (ref false)) | return false
  let .ok hit := query selected `defaultRule | return false
  let .ok plan := interpret hit | return false
  let values : List Organization.FactStatus := [.established,.negated,.undetermined]
  return plan.inputs == [`defaultRule.base,`defaultRule.excluded] &&
    values.all fun a => values.all fun b =>
      plan.evaluate (fun k => if k == `defaultRule.base then a else b) == a.and b.not

#guard exceptionScope

formalized_article controlledSample retained_from false where
  | S controlled source 7 "1"
    | NOUN "甲" .nsubj => model issuer : ObjectId := ⟨"issuer"⟩ => { explanation := "机关" }
    | VERB
      | NOUN "权" => model power : NKind := .power => { explanation := "赋权" }
      | VERB as list
        | VERB source "1[1].1"
          | VERB as branch
            | ADP .adjunction .obl
              | ADP "为" => model goal : ArgumentStructure.ThetaRole := .goal => { explanation := "目的" }
              | NOUN .obl
                | NOUN .nmod
                  | ADJ "公" .amod => model publicQuality : ObjectId := ⟨"public"⟩ => { explanation := "性质" }
                  | NOUN "益" => model purpose : ObjectId := ⟨"interest"⟩ => { explanation := "对象" }
                | NOUN "需" => model need : ObjectId := ⟨"need"⟩ => { explanation := "需求" }
            | ADP .adjunction .obl
              | ADP "据" => model basis : NormativeBasis := .sourceRequired => { explanation := "依据" }
              | NOUN .obl
                | NOUN "法" .nmod => model law : ObjectId := ⟨"law"⟩ => { explanation := "法源" }
                | NOUN "规" => model rule : ObjectId := ⟨"rule"⟩ => { explanation := "范围" }
            | ADP .adjunction .obl
              | ADP "对" => model theme : ArgumentStructure.ThetaRole := .theme => { explanation := "客体" }
              | NOUN "物" .obl => model item : ObjectId := ⟨"item"⟩ => { explanation := "标的" }
            | VERB
              | VERB "施"
              | VERB .xcomp
                | VERB "行" => model mode : ObjectId := ⟨"mode"⟩ => { explanation := "行为" }

private def checkControlled : Bool := Id.run do
  let id := controlledSample.key `controlled
  let site := {pinned id false with
    source := LawSource.SourceText.inEdition (ref false) 7 "1" "甲权为公益需据法规对物施行"}
  let .ok db := registry (some ∘ ref) (fun _ _ => some site) (fun _ _ => some site)
    [controlledSample] | return false
  let .ok sel := select db id (.unique false (ref false)) | return false
  let .ok list := query sel `controlled.list | return false
  let .ok branch := query sel `controlled.branch | return false
  let .ok item := list.cursor.powerItem (.sentence "1" 1 [1]) | return false
  let .ok p := item.controlledPower branch.cursor | return false
  let .error _ := branch.cursor.controlledPower | return false
  let .error _ := item.controlledPower list.cursor | return false
  let event : ExerciseInstance Nat := ⟨1,⟨"issuer"⟩,⟨"asset"⟩,none,⟨"mode"⟩⟩
  let .ok d := p.demands event | return false
  let .error _ := p.demands {event with mode := ⟨"other"⟩} | return false
  let facts := (d.scope :: d.purpose :: d.authority :: d.allowed :: d.qualifications).map
    (fun k => (k,Organization.FactStatus.established))
  let yes := d.evaluate ((d.performed,.established) :: facts)
  let other := {d.performed with instanceId.item := ⟨"other"⟩}
  return yes.authorized == .established && yes.exercised == .established &&
    yes.due.isNone && yes.fulfilled.isNone &&
    (d.evaluate ((other,.established) :: facts)).exercised == .undetermined &&
    (d.evaluate ((d.authority,.negated) :: facts)).authorized == .undetermined

#guard checkControlled

end StaticAscriptionFixture
