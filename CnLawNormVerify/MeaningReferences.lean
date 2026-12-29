import CnLaw.Kernel.Metadata.Declarations
import Lean.Meta.Eval
import Lean.Meta.Reduce
import Lean.Meta.PPGoal

open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 直接读取已命名模型的 expected 时保留模型依赖。穿过元组选择器时仍保留
该边界，避免只为发现引用而求值已核验的整棵版次树。 -/
private partial def namedExpectedModel? (value : Expr) : Option Name :=
  match value with
  | .proj ``LegalModel 1 receiver => receiver.constName?
  | .proj ``Prod _ receiver => namedExpectedModel? receiver
  | _ =>
    let getLast := value.getAppArgs.back?
    if value.isAppOf ``LegalModel.expected then getLast.bind Expr.constName?
    else if value.isAppOf ``Prod.fst || value.isAppOf ``Prod.snd then
      getLast.bind namedExpectedModel?
    else none

/-- 消去实际可计算的字段投影，但不展开法律计算本身。版本参数从
(Reading × parameters).2 取得时，不应将被丢弃的 Reading 计为判断依赖。 -/
private partial def judgmentReferences (value : Expr) : MetaM (Array Name) := do
  if let some model := namedExpectedModel? value then return #[model]
  let projected := match value with
    | .proj .. => true
    | _ => value.getAppFn.constName?.any fun name =>
      name == ``Prod.snd || name == ``LegalModel.Versioned.EditionCase.parameters
  if projected && !value.hasLooseBVars then
    let reduced ← Meta.whnf value
    if reduced != value then return ← judgmentReferences reduced
  match value with
  | .app f a => return (← judgmentReferences f) ++ (← judgmentReferences a)
  | .lam _ t b _ | .forallE _ t b _ =>
    return (← judgmentReferences t) ++ (← judgmentReferences b)
  | .letE _ t v b _ =>
    return (← judgmentReferences t) ++ (← judgmentReferences v) ++ (← judgmentReferences b)
  | .mdata _ e | .proj _ _ e => judgmentReferences e
  | _ => return value.getUsedConstants

private def lambdaResult : Expr → Expr
  | .lam _ _ body _ => lambdaResult body
  | body => body

/-- A generated compact fixed reader is authenticated by the actual constructor
and its exact owner, mapping and review adapter. A matching name alone is not
a certificate. Return the actual typed scope reference and review reader. -/
def fixedRetainedReader? (env : Environment) (owner : Name) : Option (Name × Name) := do
  let reader := owner.str "modelAt"
  let source := owner.str "retainedSource"
  let tree := owner.str "syntax"
  let scope := owner.str "queryScope"
  let fixed := owner.str "retainedSyntax"
  let adapter := owner.str "adaptReview"
  let review := owner.str "reviewComponentsAt"
  let module ← env.getModuleIdxFor? owner
  guard ([reader, source, tree, scope, fixed, adapter, review].all
    (fun name => env.getModuleIdxFor? name == some module))
  let body ← (env.find? source).bind (·.value?)
  let args := body.getAppArgs
  guard (body.isAppOf `CnLaw.Syntax.RetainedSource.fromFixedModel && args.size >= 3 &&
    args[args.size - 3]!.isConstOf scope && args.back!.isConstOf tree)
  let base := args[args.size - 2]!
  let model ← (env.find? owner).map ConstantInfo.type
  guard (model.isAppOf `CnLaw.LegalModel.OrderedSourceMapping && model.getAppArgs[1]? == some base)
  let mapping ← (env.find? owner).bind (·.value?)
  guard (mapping.isAppOf `CnLaw.Syntax.ClauseTree.review &&
    mapping.getAppArgs.any (·.isConstOf tree) && mapping.getAppArgs.contains base)
  let dispatch ← (env.find? reader).bind (·.value?)
  guard (dispatch.isAppOf `CnLaw.Syntax.RetainedSource.declaredModelAt? &&
    dispatch.getAppArgs.back!.isConstOf source &&
    dispatch.getAppArgs[dispatch.getAppArgs.size - 2]!.isConstOf scope)
  let syntaxAt ← (env.find? fixed).bind (·.value?)
  guard (syntaxAt.isAppOf `CnLaw.Syntax.RetainedNode.fixedFor &&
    syntaxAt.getAppArgs.back!.isConstOf tree)
  let adapt ← (env.find? adapter).bind (·.value?)
  guard (adapt.isAppOf `CnLaw.Syntax.ClauseTree.adaptReview &&
    adapt.getAppArgs.back!.isConstOf tree)
  let reviews ← (env.find? review).bind (·.value?)
  let fields := reviews.getAppArgs
  guard (reviews.isAppOf `CnLaw.Syntax.RetainedSource.fixedReviewAt? &&
    fields.size >= 5 && fields.back!.isConstOf adapter &&
    fields[fields.size - 2]!.isConstOf owner &&
    fields[fields.size - 3]! == base &&
    fields[fields.size - 4]!.isConstOf source &&
    fields[fields.size - 5]!.isConstOf scope)
  return (scope, review)

/-- A retained reader is the semantic dependency boundary. Recognize the
actual kernel operation, never the spelling of the author's declaration.
The checked option projection does not require reducing its selected tree. -/
private def retainedModelReader? (env : Environment) (value : Expr) : Option Name := do
  let reader ← value.getAppFn.constName?
  let declaration ← env.find? reader
  let body ← declaration.value?
  let body := lambdaResult body
  if body.isAppOf `CnLaw.Syntax.ArticleSentence.checkedRetainedModelAt then return reader
  if body.isAppOf `CnLaw.Syntax.RetainedSource.constantModelKnown then
    let owner := reader.getPrefix
    let some (scope, _) := fixedRetainedReader? env owner | none
    let source := owner.str "retainedSource"
    let sourceBody ← (env.find? source).bind (·.value?)
    let base := sourceBody.getAppArgs[sourceBody.getAppArgs.size - 2]!
    let args := body.getAppArgs
    guard (args.size >= 6 && args[args.size - 6]!.isConstOf scope &&
      args[args.size - 5]!.isConstOf source && args[args.size - 4]! == mkBVar 1 &&
      base.constName?.isSome && namedExpectedModel? args[args.size - 3]! == base.constName? &&
      args.back! == mkBVar 0)
    return reader
  unless body.isAppOf ``Option.get do none
  let selected ← body.getAppArgs[1]?
  let optionReader ← selected.getAppFn.constName?
  let optionDecl ← env.find? optionReader
  let optionBody ← optionDecl.value?
  if (lambdaResult optionBody).isAppOf `CnLaw.Syntax.RetainedSource.declaredModelAt? then
    some reader else none

/-- Explicit audit only: authenticate the route, then check its complete scope. -/
unsafe def fixedRetainedCoverage? (owner : Name) : MetaM Bool := do
  let env ← getEnv
  let some (scope, review) := fixedRetainedReader? env owner | return false
  -- The authenticated concrete reader carries the exact universe, types and
  -- instances. Applying those arguments directly avoids re-unifying the
  -- dependent mapping (and reducing its large quotation) during audit.
  let some reviewBody := (env.find? review).bind (·.value?) | return false
  let args := reviewBody.getAppArgs
  unless args.size == 11 do return false
  let .const _ levels := reviewBody.getAppFn | return false
  let call := mkAppN (mkConst `CnLaw.Syntax.RetainedSource.fixedAuditCoverage levels)
    (args.extract 0 6 ++ #[mkConst scope, mkConst (owner.str "modelAt"), mkConst review])
  Meta.evalExpr Bool (mkConst ``Bool) call

/-- An unresolved computation is not the same as an inspected judgment with
no named dependencies. These reasons describe dependency inventory only. -/
inductive JudgmentDependencyReason where
  | computedOptionGet
  | unsupportedExpectedShape
  | missingModelBody
  | unavailableVersionedRules
  deriving BEq

def JudgmentDependencyReason.code : JudgmentDependencyReason → String
  | .computedOptionGet => "computedOptionGet"
  | .unsupportedExpectedShape => "unsupportedExpectedShape"
  | .missingModelBody => "missingModelBody"
  | .unavailableVersionedRules => "unavailableVersionedRules"

structure JudgmentDependencyIssue where
  declaration : Name
  reason : JudgmentDependencyReason
  deriving BEq

structure MeaningReferenceInventory where
  references : Array Name := #[]
  unresolved : Array JudgmentDependencyIssue := #[]

private def inspected (refs : Array Name) : MeaningReferenceInventory := ⟨refs, #[]⟩

private def unresolvedMeaning (owner : Name) (reason : JudgmentDependencyReason) :
    MeaningReferenceInventory := ⟨#[], #[⟨owner, reason⟩]⟩

private def MeaningReferenceInventory.append (a b : MeaningReferenceInventory) :
    MeaningReferenceInventory :=
  ⟨a.references ++ b.references, b.unresolved.foldl (fun issues issue =>
    if issues.contains issue then issues else issues.push issue) a.unresolved⟩

/-- 取实际 LegalModel 构造的 expected 字段；不抽取 Reading 的依赖。 -/
private def expectedReferences (owner : Name) (value : Expr) : MetaM MeaningReferenceInventory := do
  if value.isAppOf ``LegalModel.Versioned.caseAt then
    let args := value.getAppArgs
    -- The trailing membership proof may retain the elaborated source data.
    -- Only the actual versioned rule argument is a judgment dependency.
    return inspected args[args.size - 3]!.getUsedConstants
  if value.constName?.isSome then return inspected value.getUsedConstants
  if let some reader := retainedModelReader? (← getEnv) value then
    let env ← getEnv
    if (fixedRetainedReader? env reader.getPrefix).isSome then
      if let some source := (env.find? (reader.getPrefix.str "retainedSource")).bind (·.value?) then
        return inspected (#[reader] ++ source.getAppArgs[source.getAppArgs.size - 2]!.getUsedConstants)
    return inspected #[reader]
  -- A computed Option.get may execute a whole selected article and source
  -- registry. The proof that the option is present certifies neither its
  -- judgment dependencies nor the reading/model distinction. Only inspect
  -- an explicit Some constructor (possibly a direct named constructor); an
  -- opaque producer is not a source of judgment coverage.
  if value.isAppOf ``Option.get then
    let unresolved : MetaM MeaningReferenceInventory := do
      logWarning m!"{owner}: unresolved judgment dependencies through computed Option.get"
      return unresolvedMeaning owner .computedOptionGet
    let some selected := value.getAppArgs[1]? | return ← unresolved
    let env ← getEnv
    let direct := if selected.isAppOf ``Option.some then selected else
      (selected.constName?.bind fun n => (env.find? n).bind ConstantInfo.value?).getD selected
    unless direct.isAppOf ``Option.some do return ← unresolved
    let some model := direct.getAppArgs.back? | return ← unresolved
    if model.constName?.isSome then return inspected model.getUsedConstants
    if model.isAppOf ``LegalModel.mk then
      return inspected (← judgmentReferences model.getAppArgs.back!)
    return ← unresolved
  let body ← Meta.whnf value
  if body.isAppOf ``LegalModel.mk then
    return inspected (← judgmentReferences body.getAppArgs.back!)
  return unresolvedMeaning owner .unsupportedExpectedShape

/-- 解释引用另一模型的原文不等于复用其法律判断。
直接绑定和每一版本的实际规则均只从 expected 取得判断依赖；
版本化投影及直接模型别名仍保留实际规则来源。 -/
def modelMeaningReferenceInventory (info : ConstantInfo) : MetaM MeaningReferenceInventory := do
  let typeRefs := info.type.getUsedConstants
  let some value := info.value? |
    if info.type.isAppOf ``LegalModel || info.type.isAppOf ``LegalModel.Versioned then
      return (inspected typeRefs).append (unresolvedMeaning info.name .missingModelBody)
    else return inspected typeRefs
  let ty ← Meta.whnf info.type
  if ty.isAppOf ``LegalModel.Versioned then
    let expr := mkConst info.name
    let count ← Meta.whnf (← Meta.mkAppM ``LegalModel.Versioned.ruleCount #[expr])
    let .lit (.natVal n) := count |
      return (inspected typeRefs).append (unresolvedMeaning info.name .unavailableVersionedRules)
    let mut rules ← Meta.mkAppM ``LegalModel.Versioned.rules #[expr]
    let mut result := inspected typeRefs
    for _ in [:n] do
      let row ← Meta.whnf rules
      unless row.isAppOf ``List.cons do
        return result.append (unresolvedMeaning info.name .unavailableVersionedRules)
      let args := row.getAppArgs
      result := result.append (← expectedReferences info.name args[1]!)
      rules := args[2]!
    return result
  if ty.isAppOf ``LegalModel then
    return (← expectedReferences info.name value).append (inspected typeRefs)
  return inspected (value.getUsedConstants ++ typeRefs)

/-- Existing judgment-reference consumers retain precisely the same inventory
and warnings; reporting uses the same computation, not a parallel reduction. -/
def modelMeaningReferences (info : ConstantInfo) : MetaM (Array Name) := do
  return (← modelMeaningReferenceInventory info).references
