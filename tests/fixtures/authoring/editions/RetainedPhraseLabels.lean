import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

open CnLaw CnLaw.Syntax CnLaw.LegalModel

edition_family for registered "fixture-retained-label" titled "合成版本夹具" where
  enacted ("2000-01-01", 20000101)
  amended ("2004-03-14", 20040314)
  amended ("2018-03-11", 20180311)

formalized_article labels retained_from .enacted2000 where
  | S termOrigin source 1 "1"
    | NOUN export_term sharedTerm
      | NOUN "乙" => model original : CnLaw.Objects.ObjectId := ⟨"b"⟩ => { explanation := "共享术语。" }
    | PUNCT "。"
  | S sharedClause source 1 "2"
      ({ conclusion := "合成版本测试", scopeNote := "同文异构", value := some subject })
    | NOUN "甲" => model subject : CnLaw.Objects.ObjectId := ⟨"a"⟩ => { explanation := "共享主体。" }
    | VERB category NOUN .appos retained_from .amended2004 use_term termOrigin.sharedTerm
      | NOUN "乙" => model supplement := termOrigin.original => { explanation := "共享文字。" }
    | PUNCT "。"
  | S fixedUse source 1 "3"
    | NOUN use_term termOrigin.sharedTerm
      | NOUN "乙" => model fixedObject := termOrigin.original => { explanation := "实际术语复用。" }
    | PUNCT "。"

#guard [Edition.enacted2000, .amended2004, .amended2018].all fun edition =>
  (sharedClause.termOccurrencesAt edition).any (fun term =>
    term.term == termOrigin.sharedTerm && term.spelling == "乙" && !term.declaresTerm) &&
  fixedUse.termEntries.get.any (fun term =>
    term.term == termOrigin.sharedTerm && term.spelling == "乙" && !term.declaresTerm)

private def textOf (tree : ClauseTree ReviewTypeBinding) : String :=
  String.join (tree.components.map SourceComponent.text)

#guard (sharedClause.retainedSyntax .enacted2000).join.any fun tree =>
  textOf tree == "甲乙。" &&
  (tree.children[1]?).any (fun node => node.value.cat.linguistic == some (.lex .VERB) &&
    node.value.cat.dependency.isNone)
#guard [Edition.amended2004, .amended2018].all fun edition =>
  (sharedClause.retainedSyntax edition).join.any fun tree =>
    textOf tree == "甲乙。" &&
    (tree.children[1]?).any (fun node => node.value.cat.linguistic == some (.lex .NOUN) &&
      node.value.cat.dependency == some .appos)
-- The shared lexical payload is readable under both authorized native labels.
#guard [Edition.enacted2000, .amended2004, .amended2018].all fun edition =>
  (sharedClause.retainedSyntax edition).join.any fun tree =>
    (sharedClause.supplementAtNode tree).join == some termOrigin.original &&
    (sharedClause.modelAt edition).isSome
-- The selected role is independently checked; changing it without the
-- declared edition selection cannot revive a stale source or lexical reader.
#guard (sharedClause.retainedSyntax .amended2004).join.any fun tree =>
  let wrong : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.retainedRole.isSome then
      node.annotate fun cat => { cat with linguistic := some (.lex .VERB) }
    else node
  textOf tree == textOf wrong &&
    (sharedClause.supplementAtNode wrong).isNone &&
    (sharedClause.retainedSource.evaluate .amended2004 wrong).isNone
#guard sharedClause.retainedSyntax.shapeAt .enacted2000 != sharedClause.retainedSyntax.shapeAt .amended2004
#guard sharedClause.retainedSyntax.shapeAt .amended2004 == sharedClause.retainedSyntax.shapeAt .amended2018
#guard (sharedClause.retainedSyntax.structuralSelections [Edition.enacted2000, .amended2004, .amended2018]).map Prod.fst ==
  [Edition.enacted2000, .amended2004]

private def domain := sharedClause.editionOrdinalDomain
private def base : RetainedNode Edition ReviewTypeBinding :=
  RetainedNode.fixed (ClauseTree.nativePhrase .VERB .projection [ClauseTree.writtenToken .NOUN "甲"])
private def first := RetainedPhraseLabelWindow.within domain (some Edition.amended2004) none ⟨.lex .NOUN, .projection, some .appos⟩
private def second := RetainedPhraseLabelWindow.within domain (some Edition.amended2018) none ⟨.lex .ADJ, .projection, some .amod⟩
#guard ((base.withLabels domain [first, second]).select .amended2018).isNone
#guard ((base.withLabels domain [first, second]).select .amended2004).join.any (fun t => t.value.cat.dependency == some .appos)
#guard ((base.withLabels domain [{ first with first := 9 }]).select .enacted2000).isNone

example : (base.withLabels domain [first]).select .amended2004 =
    (base.withLabels domain [first]).select .amended2018 := by
  apply RetainedNode.select_eq_of_shape_eq
  decide
