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

/-- A retained reader is the semantic dependency boundary. Recognize the
actual kernel operation, never the spelling of the author's declaration.
The checked option projection does not require reducing its selected tree. -/
private def retainedModelReader? (env : Environment) (value : Expr) : Option Name := do
  let reader ← value.getAppFn.constName?
  let declaration ← env.find? reader
  let body ← declaration.value?
  let body := lambdaResult body
  if body.isAppOf `CnLaw.Syntax.ArticleSentence.checkedRetainedModelAt then return reader
  unless body.isAppOf ``Option.get do none
  let selected ← body.getAppArgs[1]?
  let optionReader ← selected.getAppFn.constName?
  let optionDecl ← env.find? optionReader
  let optionBody ← optionDecl.value?
  if (lambdaResult optionBody).isAppOf `CnLaw.Syntax.RetainedSource.declaredModelAt? then
    some reader else none

/-- 取实际 LegalModel 构造的 expected 字段；不抽取 Reading 的依赖。 -/
private def expectedReferences (value : Expr) : MetaM (Array Name) := do
  if value.isAppOf ``LegalModel.Versioned.caseAt then
    let args := value.getAppArgs
    -- The trailing membership proof may retain the elaborated source data.
    -- Only the actual versioned rule argument is a judgment dependency.
    return args[args.size - 3]!.getUsedConstants
  if value.constName?.isSome then return value.getUsedConstants
  if let some reader := retainedModelReader? (← getEnv) value then return #[reader]
  let body ← Meta.whnf value
  if body.isAppOf ``LegalModel.mk then
    return ← judgmentReferences body.getAppArgs.back!
  return #[]

/-- 解释引用另一模型的原文不等于复用其法律判断。
直接绑定和每一版本的实际规则均只从 expected 取得判断依赖；
版本化投影及直接模型别名仍保留实际规则来源。 -/
def modelMeaningReferences (info : ConstantInfo) : MetaM (Array Name) := do
  let typeRefs := info.type.getUsedConstants
  let some value := info.value? | return typeRefs
  let ty ← Meta.whnf info.type
  if ty.isAppOf ``LegalModel.Versioned then
    let expr := mkConst info.name
    let count ← Meta.whnf (← Meta.mkAppM ``LegalModel.Versioned.ruleCount #[expr])
    let .lit (.natVal n) := count | return typeRefs
    let mut rules ← Meta.mkAppM ``LegalModel.Versioned.rules #[expr]
    let mut refs := typeRefs
    for _ in [:n] do
      let row ← Meta.whnf rules
      unless row.isAppOf ``List.cons do return refs
      let args := row.getAppArgs
      refs := refs ++ (← expectedReferences args[1]!)
      rules := args[2]!
    return refs
  if ty.isAppOf ``LegalModel then
    return (← expectedReferences value) ++ typeRefs
  return value.getUsedConstants ++ typeRefs
