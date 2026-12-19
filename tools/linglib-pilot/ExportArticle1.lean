import ExportCompiledSyntax
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

open CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution.StateInstitutions

/-- AI: Check the compiled Linglib terminals, not the author spelling or a
separate table of categories. -/
private def nativeWordCount (tree : ClauseTree ReviewTypeBinding) : Option Nat := do
  let words := PhraseStructure.Tree.terminals tree
  guard <| words.all fun (category, _) =>
    match category.linguistic with
    | some (.lex _) => true
    | _ => false
  return words.length

#guard [nativeWordCount stateNature.syntax,
  nativeWordCount fundamentalSystem.syntax,
  nativeWordCount partyLeadership.syntax,
  nativeWordCount prohibitUndermine.syntax] ==
  [some 20, some 8, some 9, some 9]

private partial def nativeAdjunctions (tree : ClauseTree ReviewTypeBinding) : Nat :=
  (match tree.value with
   | .phrase _ .adjunction => 1
   | _ => 0) + (tree.children.map nativeAdjunctions).sum

#guard [nativeAdjunctions stateNature.syntax,
  nativeAdjunctions fundamentalSystem.syntax,
  nativeAdjunctions partyLeadership.syntax,
  nativeAdjunctions prohibitUndermine.syntax] == [5, 1, 1, 0]

private partial def nativeConjuncts (tree : ClauseTree ReviewTypeBinding) : Nat :=
  (if tree.value.cat.dependency == some .conj then 1 else 0) +
    (tree.children.map nativeConjuncts).sum

#guard [nativeConjuncts stateNature.syntax,
  nativeConjuncts fundamentalSystem.syntax,
  nativeConjuncts partyLeadership.syntax,
  nativeConjuncts prohibitUndermine.syntax] == [2, 0, 0, 1]

#eval LinglibPilot.dumpCompiledSyntax
  CnLaw.Semantics.Constitution.StateInstitutions.article1.reviewProjection
