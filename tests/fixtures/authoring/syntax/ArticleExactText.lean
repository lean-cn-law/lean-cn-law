import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Static

/-! Exact independent source and word-span preservation in the native static
source tree, including punctuation, 25/50-leaf stress under ordinary limits,
conditional/focal attachment and rejection of valid but wrong-text programs. -/
namespace CnLaw.ExactTextChecks
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LawSource

edition_family for registered "fixture-law" titled "Exact source fixture" where
  enacted ("v1",20200101)

private def sourceTokens : List String :=
  ["审核组", "按照", "暂行", "清单", "，", "借助", "两类", "仪器", "和", "表格", "，",
   "检查", "北座", "设备", "，", "检查", "东座", "和", "南座", "线路", "，", "检查", "西座", "设施", "。"]

private def sourceText : String :=
  "审核组按照暂行清单，借助两类仪器和表格，检查北座设备，检查东座和南座线路，检查西座设施。"

private def compoundTokens : List String := ["材料", "齐全", "的", "，", "机关", "应当", "登记", "。"]
private def compoundText := "材料齐全的，机关应当登记。"

formalized_article fixture retained_from .enactedv1 where
  | S short source 2 "3"
    | NOUN "审核组" .nsubj
    | ADP .adjunction .obl
      | ADP "按照"
      | NOUN .obl
        | ADJ "暂行" .amod
        | NOUN "清单"
    | PUNCT "，"
    | ADP .adjunction .obl
      | ADP "借助"
      | NOUN .obl
        | DET "两类" .det
        | NOUN
          | NOUN "仪器"
          | CCONJ "和"
          | NOUN "表格" .conj
    | PUNCT "，"
    | VERB
      | VERB
        | VERB "检查"
        | NOUN .obj
          | PROPN "北座" .nmod
          | NOUN "设备"
      | PUNCT "，"
      | VERB .conj
        | VERB "检查"
        | NOUN .obj
          | NOUN .adjunction .nmod
            | PROPN "东座"
            | CCONJ "和"
            | PROPN "南座" .conj
          | NOUN "线路"
      | PUNCT "，"
      | VERB .conj
        | VERB "检查"
        | NOUN .obj
          | PROPN "西座" .nmod
          | NOUN "设施"
    | PUNCT "。"

  | S compound source 2 "5"
    | S .conditional
      | NOUN "材料" .nsubj
      | ADJ "齐全"
      | PART "的" .mark
    | PUNCT "，"
    | S
      | NOUN "机关" .nsubj
      | VERB
        | AUX "应当" .aux
        | VERB "登记"
    | PUNCT "。"

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (paragraph,text) ← if key == fixture.key `short then some (3,sourceText)
    else if key == fixture.key `long then some (4,sourceText ++ sourceText)
    else if key == fixture.key `compound then some (5,compoundText) else none
  return ⟨key,⟨"independent-fixture","fixture-digest",2,[paragraph]⟩,.paragraph (toString paragraph),
    SourceText.inEdition ref 2 (toString paragraph) text⟩

-- Compose the exact compiled 25-leaf native program twice, not a second
-- hand-authored token table. Each copy loses only its former top-level
-- owner/address; the new actual single root is independently pinned at 4.
private def repeatSource (article : Article Edition Label Bindings) :
    Option (Article Edition Label Bindings) := do
  let [source] := article.sentences.filter (·.owner == `short) | none
  let root ← source.rows.getLast?
  let .branch _ := root.row.shape | none
  let body := source.rows.dropLast
  guard (source.constructorOrigins.isEmpty && root.row.value.isNone &&
    root.row.exports.isEmpty && root.row.input.isNone &&
    body.all (fun entry => entry.row.names.isEmpty && entry.row.exports.isEmpty &&
      entry.row.value.isNone && entry.row.input.isNone))
  let nestedRow := { root.row with
    names := []
    grammar := {root.row.grammar with address := none} }
  let nested := { root with row := nestedRow }
  let twiceRow := { root.row with
    names := [`long]
    shape := .branch 2
    grammar := {root.row.grammar with address := none} }
  let twice := { root with row := twiceRow }
  let copy := body ++ [nested]
  let long := { source with
    owner := `long
    addresses := source.addresses.map fun (window,_) => (window,.paragraph "4")
    rows := copy ++ copy ++ [twice] }
  return {article with sentences := article.sentences ++ [long]}

private def dbFor := do
  let actual ← repeatSource fixture
  (registry editionFamily.reference? (fun k r =>
    if editionFamily.reference? .enactedv1 == some r then pin k .enactedv1 else none)
    pin [actual]).toOption

private def exactLeaves {db : Registry Edition} {key : ProvisionId} (s : Selected db key) (expected : List String) (text : String) : Bool := Id.run do
  let index := s.record.tree.index
  let leaves := index.nodes.toList.filterMap fun node => match node.row.shape with
    | .token word => some (word,node.first,node.stop)
    | .branch _ => none
  unless leaves.map (·.1) == expected && leaves.length == expected.length &&
      index.text == text && s.record.site.source.quotation == text do return false
  let mut offset := 0
  for (word,first,stop) in leaves do
    unless first == offset && stop == first + word.length &&
      String.ofList ((text.toList.drop first).take (stop-first)) == word do return false
    offset := stop
  let some root := Cursor.at? s (index.nodes.size-1) | return false
  return offset == text.length && root.node.first == 0 && root.node.stop == text.length &&
    root.spelling == text && validate s s.record.site s.record.tree.rows

-- The native selected source carries the checked equality as a proof,
-- not just a display string or unverified token concatenation.
example {E G V : Type} {db : Archive E G V} {key : ProvisionId}
    (s : Selected db key) : s.record.tree.index.text = s.record.site.source.quotation := by
  have h := s.verified
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

#guard (show Option Bool from do
  let db ← dbFor
  let short ← (db.atEdition (fixture.key `short) .enactedv1).toOption
  let long ← (db.atEdition (fixture.key `long) .enactedv1).toOption
  let compound ← (db.atEdition (fixture.key `compound) .enactedv1).toOption
  let repeated ← Cursor.at? long (long.record.tree.index.nodes.size - 1)
  let [left,right] ← repeated.children | none
  guard (left.spelling == sourceText && right.spelling == sourceText &&
    left.node.first == 0 && left.node.stop == right.node.first &&
    right.node.stop == (sourceText ++ sourceText).length)
  let root ← Cursor.at? compound (compound.record.tree.index.nodes.size - 1)
  let [premise,comma,focus,period] ← root.children | none
  guard (sourceTokens.length == 25 && (sourceTokens ++ sourceTokens).length == 50 &&
    exactLeaves short sourceTokens sourceText &&
    exactLeaves long (sourceTokens ++ sourceTokens) (sourceText ++ sourceText) &&
    exactLeaves compound compoundTokens compoundText &&
    premise.node.row.grammar.link == some .conditional && premise.spelling == "材料齐全的" &&
    comma.spelling == "，" && focus.node.row.grammar.link.isNone &&
    focus.spelling == "机关应当登记" && period.spelling == "。" &&
    premise.node.stop == comma.node.first && comma.node.stop == focus.node.first &&
    focus.node.stop == period.node.first)
  return true) == some true

private def wrongTextRejected : Option Bool := do
  let db ← dbFor
  let key := fixture.key `short
  let s ← (db.atEdition key .enactedv1).toOption
  let rows := s.record.tree.rows
  -- Delete the final punctuation and repair only root arity; the program
  -- must remain a valid tree to exercise exact text, not malformed syntax.
  let root ← rows.getLast?
  let .branch arity := root.shape | none
  let prior := rows.dropLast
  let last ← prior.getLast?
  guard (last.shape == .token "。" && arity > 1)
  let truncated ← certify (prior.dropLast ++ [{root with shape := .branch (arity-1)}])
  -- Reverse the leaf spellings alone. Preserve the same branch geometry,
  -- so rejection is due to the actual independent quotation.
  let (reversed,remaining) := rows.foldl (fun (acc,pending) row =>
    match row.shape,pending with
    | .token _, word :: rest => (acc ++ [{row with shape := .token word}],rest)
    | _, _ => (acc ++ [row],pending)) ([],sourceTokens.reverse)
  guard remaining.isEmpty
  let reversedTree ← certify reversed
  guard (truncated.index.text == String.join (sourceTokens.take 24) &&
    reversedTree.index.text == String.join sourceTokens.reverse &&
    truncated.index.text != sourceText && reversedTree.index.text != sourceText)
  for tree in [truncated,reversedTree] do
    guard (!validate s s.record.site tree.rows)
    let altered := { s.record with tree := tree }
    let bad : Registry Edition := { db with
      record := fun k e => if k == key then Except.ok altered else db.record k e }
    let .error .wrongSource := bad.atEdition key .enactedv1 | none
  return true
#guard wrongTextRejected == some true

end CnLaw.ExactTextChecks
