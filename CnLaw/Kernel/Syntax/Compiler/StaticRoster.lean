import CnLaw.Kernel.Syntax.Compiler.StaticArticle
import Lean.Meta.Transform

/-! Meta-only roster for tooling. The author command does not import this
module. All declarations come from the existing actual `static_article` tag;
no file naming, term-text matching or second compiler is involved. -/
namespace CnLaw.Syntax.Static.Lower.StaticRoster
open Lean Lean.Meta Lean.Elab

/-- Non-constructor literal reifiers used by Compiler.Projection and Lean's
standard ToExpr for names. These are the only callable constants permitted
inside the closed data (never an authored model, resolver or producer). -/
private def staticLiteralPrimitive (n : Name) : Bool :=
  [``CnLaw.Objects.ObjectId.ofString, ``CnLaw.ArticleId.ordinary,
   ``CnLaw.ArticleId.inserted, ``CnLaw.ArticleId.dotted, ``Nat.zero_lt_succ,
   ``Lean.Name.mkStr1, ``Lean.Name.mkStr2, ``Lean.Name.mkStr3, ``Lean.Name.mkStr4,
   ``Lean.Name.mkStr5, ``Lean.Name.mkStr6, ``Lean.Name.mkStr7, ``Lean.Name.mkStr8,
   ``List.toArray,
   ``Artifact.literalAttachment, ``Artifact.literalLabel, ``Artifact.literalRow,
   ``Artifact.literalTimed, ``Artifact.literalTimedRow, ``Artifact.literalBareTimedRow,
   ``Artifact.literalList4, ``Artifact.literalIdentityBinding].contains n

/-- Lean's actual Nat reifier uses the standard numeral instance application.
Accept only the exact fully applied shape with matching literal argument; no
other OfNat type, custom instance, or computed numeric expression is evidence. -/
private def staticNatLiteral (e : Expr) : Bool :=
  if !e.isAppOfArity ``OfNat.ofNat 3 then false
  else
    let a := e.getAppArgs
    match a[1]!.consumeMData with
    | .lit (.natVal n) =>
      let inst := a[2]!.consumeMData
      a[0]!.consumeMData.isConstOf ``Nat &&
        inst.isAppOfArity ``instOfNatNat 1 &&
        inst.appArg!.consumeMData == mkRawNatLit n
    | _ => false

private def staticLiteralConstant (env : Environment) (n : Name) : Bool :=
  staticLiteralPrimitive n || match env.find? n with
    | some (.ctorInfo _) | some (.inductInfo _) => true
    | _ => false

/-- Check only the reified expression. No reduction, evaluation, unfolding,
or expansion of historical trees. The standard numeral application is checked
as a whole, and all other function heads must be structural constructors/types
or the named literal primitives above. -/
private def literalStaticData (env : Environment) (data : Expr) : Bool :=
  (data.findExt? fun subterm =>
    if staticNatLiteral subterm then .done
    else
      match subterm with
      | .app .. =>
        match subterm.getAppFn.consumeMData with
        | .const n _ => if staticLiteralConstant env n then .visit else .found
        | _ => .found
      | .const n _ => if staticLiteralConstant env n then .visit else .found
      | .mdata .. | .lit .. | .sort .. => .visit
      | _ => .found).isNone

/-- Inspect the actual canonical declaration emitted by projectArticle.
The static compiler projects one literal ArticleData through a named edition
domain; discovery separately verifies the family, source and exact positions. -/
def canonicalStaticArticleBody (env : Environment) (body : Expr) : Bool :=
  let e := body.consumeMData
  if !e.isAppOfArity ``CnLaw.Syntax.Static.Artifact.ArticleData.toArticle 3 then false
  else
    let args := e.getAppArgs
    let data := args[1]!.consumeMData
    data.isAppOfArity ``CnLaw.Syntax.Static.Artifact.ArticleData.mk 5 &&
      args[2]!.consumeMData.isConst && literalStaticData env data


/-- The existing persistent compiler tag is the one owner inventory. -/
def moduleArticles (env : Environment) (i : ModuleIdx) : Array Name :=
  CnLaw.Syntax.Static.Lower.staticArticleTag.ext.getModuleEntries env i

/-- A tag alone is not proof of canonical static author data. -/
def canonicalArticle (env : Environment) (decl : Name) : Bool :=
  CnLaw.Syntax.Static.Lower.staticArticleTag.hasTag env decl &&
    (env.find? decl).any (fun info => info.value?.any (canonicalStaticArticleBody env))

/-- Tool-produced list of actual imported source declarations with exactly the
requested article type. An explicit module catalog must identify a unique
canonical author per module. Without a catalog, only the already imported
canonical authors of the requested instrument/edition type are included.
This does not modify a caller's explicit `registryFor` input or infer evidence. -/
def expression (articleType : Expr) (modules : Option (List Name) := none) : MetaM Expr := do
  let actualType ← whnf articleType
  unless actualType.isAppOfArity ``Article 3 do throwError "expected a typed Article roster"
  let args := actualType.getAppArgs
  unless (← isDefEq args[1]! (mkConst ``Label)) && (← isDefEq args[2]! (mkConst ``Bindings)) do
    throwError "expected canonical article grammar and bindings"
  let env ← getEnv
  let candidates ← match modules with
    | none => pure ((List.range env.header.moduleNames.size).flatMap fun i =>
        (moduleArticles env i).toList)
    | some selected => do
      let mut seen : NameSet := {}
      for m in selected do
        if seen.contains m then throwError "duplicate source module"
        seen := seen.insert m
      selected.mapM fun m => do
        let some i := env.getModuleIdx? m | throwError "Missing source module {m}"
        let #[decl] := moduleArticles env i | throwError "Expected exactly one compiled article in {m}"
        return decl
  let mut included : NameSet := {}
  let mut roster := []
  for decl in candidates do
    let info ← getConstInfo decl
    if ← isDefEq info.type articleType then
      unless canonicalArticle env decl do throwError "Noncanonical static article {decl}"
      if included.contains decl then throwError "Duplicate registered article declaration"
      included := included.insert decl
      roster := mkConst decl :: roster
    else if modules.isSome then throwError "Article edition type mismatch: {decl}"
  unless !roster.isEmpty do throwError "Empty registered source roster"
  Meta.mkListLit articleType roster.reverse

/-- Explicitly opt in to the actual imported same-law roster in tools or tests.
Ordinary authored articles do not import this module. Negative tests continue
to pass an exact list to `registryFor` without any implicit supplementation. -/
syntax (name := registeredArticlesTerm) "registered_articles%" : term

@[term_elab registeredArticlesTerm] def elabRegisteredArticles : Term.TermElab := fun _ expected => do
  let some expected := expected | throwError "Specify the typed Article list for registered_articles%"
  let type ← whnf expected
  unless type.isAppOfArity ``List 1 do throwError "Expected a typed Article list"
  expression type.appArg!

end CnLaw.Syntax.Static.Lower.StaticRoster
