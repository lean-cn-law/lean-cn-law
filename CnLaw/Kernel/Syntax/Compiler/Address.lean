import CnLaw.Kernel.Syntax.Compiler.Grammar
import CnLaw.Kernel.Source.LawSource
import CnLaw.Kernel.Syntax.Source.Program

namespace CnLaw.Syntax
open Lean

def articleIdValue (s : TSyntax `articleSourceNumber) : Except String ArticleId := do
  if s.raw.isOfKind `CnLaw.Syntax.articleBodySourceNumber then return ArticleId.body
  match s with
  | `(articleSourceNumber| $n:num) => return .ordinary n.getNat
  | `(articleSourceNumber| $v:str) =>
    let some k := ArticleId.parseKey? v.getString | throw "invalid article identity"
    return k
  | _ => throw "invalid source number"

def articleIdTerm (source : TSyntax `articleSourceNumber) : MacroM (TSyntax `term) := do
  let article ← match articleIdValue source with
    | .ok a => pure a
    | .error e => Macro.throwErrorAt source e
  match article.extension with
  | .plain => `(CnLaw.ArticleId.ordinary $(quote article.base))
  | .inserted suffix _ => `(CnLaw.ArticleId.inserted $(quote article.base) $(quote suffix))
  | .dotted label _ => `(CnLaw.ArticleId.dotted $(quote article.base) $(quote label))

def positionTerm (spelling : TSyntax `str) : MacroM (TSyntax `term) := do
  match CnLaw.LawSource.ArticlePosition.parse? spelling.getString with
  | some .article => `(CnLaw.LawSource.ArticlePosition.article)
  | some (.paragraph label) => `(CnLaw.LawSource.ArticlePosition.paragraph $(quote label))
  | some (.sentence label ordinal nodes) =>
    `(CnLaw.LawSource.ArticlePosition.sentence $(quote label) $(quote ordinal) $(quote nodes))
  | none => Macro.throwErrorAt spelling "invalid structural source address"

/- The same explicit source-window decoder is shared by the compiler
and the registered raw grammar reader. It has no semantic payload context. -/
namespace SourceWindow
open CnLaw.Syntax.Static
private abbrev Term := TSyntax `term
private abbrev Result := Except String

private def badWindow {α : Type} (stx : Syntax) (msg : String) : Result α :=
  .error s!"at byte {stx.getPos?.map (·.byteIdx)}: {msg}"

def ord (size : Nat) (ordinal : Name → Option Nat) (s : Term) : Result Nat := do
  if s.raw.isIdent then
    let some i := ordinal s.raw.getId | badWindow s "unregistered edition"
    if i >= size then badWindow s "out of domain"
    return i
  unless s.raw.isOfKind `Lean.Parser.Term.dotIdent && s.raw[1].isIdent do
    badWindow s "expected registered edition"
  let some n := ordinal s.raw[1].getId | badWindow s "unknown edition"
  unless n < size do badWindow s "out of domain"
  return n

def bounds (size : Nat) (ordinal : Name → Option Nat) (first last : Option Term) : Result Interval := do
  let a := (← first.mapM (ord size ordinal)).getD 0
  let b := (← last.mapM (ord size ordinal)).getD (size - 1)
  unless a ≤ b && b < size do throw "invalid source window"
  return ⟨a,b⟩

def nodeWindow (size : Nat) (ordinal : Name → Option Nat) (w : TSyntax `articleNodeWindow) : Result Interval := do
  match w with
  | `(articleNodeWindow| retained_from $lo:term through $hi:term) => bounds size ordinal (some lo) (some hi)
  | `(articleNodeWindow| retained_from $lo:term) => bounds size ordinal (some lo) none
  | `(articleNodeWindow| through $hi:term) => bounds size ordinal none (some hi)
  | _ => badWindow w "invalid node window"

/-- The exact source sentence window used by both lowering and retained
grammar inspection. Source numbering and legal model fields are independent. -/
def itemScope (size : Nat) (ordinal : Name → Option Nat) (articleScope : Interval)
    (s : Syntax) : Result (Interval × Bool) := do
  unless [`CnLaw.Syntax.articleSourceAddressInForce, `CnLaw.Syntax.articleInheritedSourceAddress,
      `CnLaw.Syntax.articleDeclaredSourceModel, `CnLaw.Syntax.articleInheritedSourceModel].contains s.getKind do
    badWindow s "invalid source sentence"
  let explicit := s.isOfKind `CnLaw.Syntax.articleSourceAddressInForce ||
    s.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel
  let review := s.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel ||
    s.isOfKind `CnLaw.Syntax.articleInheritedSourceModel
  let pos := if explicit then 5 else 4
  let some scopeNode := s.getArgs[pos + (if review then 2 else 1)]? | badWindow s "missing source sentence window slot"
  match (scopeNode.getArgs[0]?.map (fun w => (⟨w⟩ : TSyntax `articleEditionScope))) with
  | none => pure (articleScope, false)
  | some w =>
    match w with
    | `(articleEditionScope| inserted_from $lo:term $[through $hi:term]?) => pure (← bounds size ordinal (some lo) hi, true)
    | `(articleEditionScope| retained_from $lo:term $[through $hi:term]?) => pure (← bounds size ordinal (some lo) hi, false)
    | _ => badWindow w "invalid sentence window"

end SourceWindow

end CnLaw.Syntax
