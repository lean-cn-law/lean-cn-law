import CnLaw.Kernel.Syntax.Compiler.Static
import CnLaw.Kernel.Syntax.Compiler.Address

namespace CnLaw.Syntax.Static.Lower
open Lean

initialize staticArticleTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `static_article "Static authored article with registered edition ordinals"

private def period (domain lo : Term) (hi : Option Term) : MacroM Term := do
  match hi with
  | some last => `(Interval.ofBounds $domain (some $lo) (some $last))
  | none => `(Interval.ofBounds $domain (some $lo) none)

private def window (domain : Term) (w : Syntax) : MacroM Term := do
  let `(articleSourceWindow| retained_from $lo:term $[through $hi:term]?) :=
    (⟨w⟩ : TSyntax `articleSourceWindow) | Macro.throwErrorAt w "invalid source window"
  period domain lo hi

private def numbering (domain scope : Term) (root : TSyntax `articleRootSource) : MacroM Term := do
  let n ← articleIdTerm ⟨root.raw[0]⟩
  if !root.raw.isOfKind `CnLaw.Syntax.articleRootSourceWindows then return ← `([($scope,$n)])
  let w ← window domain root.raw[1]
  let mut rows := #[ ← `(($w,$n)) ]
  for line in root.raw[2].getArgs do
    let n ← articleIdTerm ⟨line[1]⟩
    let w ← window domain line[2]
    rows := rows.push (← `(($w,$n)))
  `([$rows,*])

private def paths (domain scope : Term) (number : Option (TSyntax `articleSourceNumber))
    (addr : Syntax) : MacroM Term := do
  let p ← positionTerm ⟨addr[0]⟩
  if !addr.isOfKind `CnLaw.Syntax.articleSourceParagraphWindows then return ← `([($scope,$p)])
  let w ← window domain addr[1]
  let mut rows := #[ ← `(($w,$p)) ]
  for line in addr[2].getArgs do
    if let some n := line[1].getArgs[0]? then
      let some declared := number | Macro.throwErrorAt n "expected an inherited number"
      if (← articleIdValue ⟨n⟩) != (← articleIdValue declared) then
        Macro.throwErrorAt n "number changes belong to the article"
    let p ← positionTerm ⟨line[2]⟩
    let w ← window domain line[3]
    rows := rows.push (← `(($w,$p)))
  `([$rows,*])

private def lowerItem (domain articleScope : Term) (root : Option Term)
    (item : TSyntax `articleSentenceSpec) : MacroM Term := do
  let s := item.raw
  let owner := s[2].getId
  let explicit := s.isOfKind `CnLaw.Syntax.articleSourceAddressInForce ||
    s.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel
  let review := s.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel ||
    s.isOfKind `CnLaw.Syntax.articleInheritedSourceModel
  let pos := if explicit then 5 else 4
  let number : Option (TSyntax `articleSourceNumber) := if explicit then some ⟨s[4]⟩ else none
  let numbers ← match number, root with
    | some n, none =>
      let printed ← articleIdTerm n
      `([($articleScope,$printed)])
    | none, some values => pure values
    | _, _ => Macro.throwErrorAt s "expected exactly one source numbering declaration"
  let scopeNode := s[pos + (if review then 2 else 1)]
  let (scope, inserted) ← match (scopeNode.getArgs[0]?.map (fun w => (⟨w⟩ : TSyntax `articleEditionScope))) with
    | none => pure (articleScope, false)
    | some w =>
      match w with
      | `(articleEditionScope| inserted_from $lo:term $[through $hi:term]?) => pure (← period domain lo hi, true)
      | `(articleEditionScope| retained_from $lo:term $[through $hi:term]?) => pure (← period domain lo hi, false)
      | _ => Macro.throwErrorAt w "invalid sentence window"
  let addresses ← paths domain scope number s[pos]
  let mut fields : Fields := {}
  let mut conclusion ← `(none)
  let mut note ← `(none)
  if review then
    let `(({ $annotations:structInstField,* })) := (⟨s[pos+1]⟩ : Term) |
      Macro.throwErrorAt s[pos+1] "expected static root metadata"
    let mut seen : NameSet := {}
    for field in annotations.getElems do
      let `(Lean.Parser.Term.structInstField| $key:ident := $v:term) := field |
        Macro.throwErrorAt field "expected named field"
      if seen.contains key.getId then Macro.throwErrorAt key "duplicate root annotation"
      seen := seen.insert key.getId
      match key.getId with
      | `conclusion => conclusion ← `(some $v)
      | `scopeNote => note ← `(some $v)
      | _ => Macro.throwErrorAt key "unsupported semantic root field"
  else if explicit && !s[7].getArgs.isEmpty then
    let m := s[7]
    let key := owner ++ m[1].getId
    let ty := m[2].getArgs[1]?.map (fun t => (⟨t⟩ : Term))
    if let some v := m[3].getArgs[1]? then
      fields ← bound fields key ty ⟨v⟩
    else
      if ty.isSome then Macro.throwErrorAt m "typed model requires a value"
      fields := {fields with names := #[key]}
  let rows ← program domain owner fields (s.getArgs.back!.getArgs.map fun c => ⟨c⟩)
  `(Sentence.mk $(quote owner) $numbers $addresses $scope $(quote inserted) $rows $conclusion $note)

/-- A single static declaration per authored article. -/
def article (domain : Term) (cmd : Syntax) (ns : Name := .anonymous) : MacroM (TSyntax `command) := do
  let `(formalized_article $name:ident retained_from $first:term $[through $last:term]?
       $[source $root:articleRootSource]? where $items:articleSentenceSpec*) := cmd |
    Macro.throwErrorAt cmd "expected a registered article domain"
  let scope ← period domain first last
  let numbers ← root.mapM (numbering domain scope)
  let sentences ← items.mapM (lowerItem domain scope numbers)
  let prepared := mkIdentFrom name (Name.mkSimple "articlePreparedWindows")
  `(@[static_article] def $name := Article.mk ($prepared).family.instrument $(quote name.getId) $domain $scope [$sentences,*] $(quote ns))

end CnLaw.Syntax.Static.Lower
