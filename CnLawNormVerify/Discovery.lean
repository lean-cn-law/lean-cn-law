import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionManners
import CnLaw.Semantics.Shared.NominalLanguage
import CnLaw.Semantics.Shared.HeadResponsibility
import Lean

/-! 仅供生成器使用：从已编译的模型环境取得标记声明，不分析 Lean 源文件。 -/
open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel

private def identityFields : LawIdentity → List (String × Json)
  | .registered id => [("registration", toJson "registered"), ("law", toJson id), ("title", toJson "")]
  | .pending key title => [("registration", toJson "pending"), ("law", toJson key), ("title", toJson title)]

/-- Keep old numeric JSON for ordinary/inserted identifiers. Dotted identifiers
use the full printed string, so a legacy numeric reader cannot treat them
as ordinary or inserted articles. -/
def articleJson (id : ArticleId) : Json :=
  match id.numberedParts? with
  | some (base, _) => toJson base
  | none => toJson id.key

def articleSuffixJson (id : ArticleId) : Json :=
  toJson (id.numberedParts?.map Prod.snd |>.getD 0)


/-- 消去实际可计算的字段投影，但不展开法律计算本身。版本参数从
(Reading × parameters).2 取得时，不应将被丢弃的 Reading 计为判断依赖。 -/
private partial def judgmentReferences (value : Expr) : MetaM (Array Name) := do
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

/-- 取实际 LegalModel 构造的 expected 字段；不抽取 Reading 的依赖。 -/
private def expectedReferences (value : Expr) : MetaM (Array Name) := do
  if value.isAppOf ``LegalModel.Versioned.caseAt then
    let args := value.getAppArgs
    -- The trailing membership proof may retain the elaborated source data.
    -- Only the actual versioned rule argument is a judgment dependency.
    return args[args.size - 3]!.getUsedConstants
  if value.constName?.isSome then return value.getUsedConstants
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

/-- 只展开实际判断依赖，不把 Reading 中引用的原文当作模型使用。
展开止于通用内核；输出用于名称来源与语义组成的交叉核验，不推定授权。 -/
private def meaningClosure (env : Environment) (initial : Array Name) : MetaM (Array Name) := do
  let mut pending := initial
  let mut seen : Std.HashSet Name := {}
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if seen.contains name then continue
    seen := seen.insert name
    if let some index := env.getModuleIdxFor? name then
      if env.header.moduleNames[index]!.toString.startsWith "CnLaw.Semantics." then
        if let some info := env.find? name then
          pending := pending ++ (← modelMeaningReferences info)
  return seen.toArray

private def sourceJson (source : SourceText) : Json :=
  let p := source.provision
  Json.mkObj (identityFields p.law ++ [("edition",toJson p.edition),
    ("article",articleJson p.article),("suffix",articleSuffixJson p.article),
    ("paragraph",toJson p.paragraph),("quotation",toJson source.quotation)])

private def readingJson (reading : CnLaw.Interpretation.Reading SourceText) : Json :=
  Json.mkObj [("source",sourceJson reading.source),
    ("methods",toJson (reading.methods.map reprStr)),("conclusion",toJson reading.conclusion),
    ("scopeNote",toJson reading.scopeNote),("assumptions",toJson reading.assumptions),
    ("externalFacts",toJson reading.externalFacts),
    ("supporting",toJson (reading.supporting.map fun s => Json.mkObj [
      ("source",sourceJson s.source),("role",toJson (reprStr s.role)),("scopeNote",toJson s.scopeNote)]))]

private def normalizedType (type : Expr) : MetaM String := do
  return (← withOptions (fun o => o.setBool `pp.fullNames true)
    (Meta.ppExpr (← Meta.reduceAll type))).pretty

/-- 分类依据编译后的真实类型；词性标签不决定该定义是判断还是限定规则。 -/
private def semanticShape (type : Expr) : MetaM String :=
  Meta.forallTelescope type fun args result => do
    let mut result ← Meta.whnf result
    if result.isAppOf ``Option then result ← Meta.whnf result.getAppArgs[0]!
    if result.isAppOf ``CnLaw.Semantics.Shared.ActionManners.ModifierRule then return "modifierRule"
    if result.isAppOf ``CnLaw.Semantics.Shared.HeadResponsibility.Policy then return "designationRule"
    if !args.isEmpty && result.isConstOf ``CnLaw.Organization.FactStatus then return "judgment"
    return "other"


/-! 成立结果路径的保守抽象，不读取中文或把词性标签当成法律规则。
`mayEstablish` 只是可能成立的上界，不证明存在成立个案；未识别表达式保留 opaque。
合取合并必要限定，析取及条件分支只保留各个可能成立分支共有的限定。
Shared 限定组合器的返回成立必经 assess；引用、未使用 let、孤立读取都不算结果约束。
这只检查程序组合，不确认解释、个案事实、授权或整个条文已建模。 -/
section FlowContracts
open CnLaw.Organization CnLaw.Semantics.Shared.ActionManners

private theorem positive_modifier_requires_assessment [DecidableEq Q]
    (r : ModifierRule Q Facts) (action : CnLaw.Semantics.Shared.ActionVocabulary.Action)
    (qualifier : Q) (base : FactStatus) (facts : Facts) :
    qualifyModifier (some r) action qualifier base facts = .established → r.assess facts = .established := by
  simp only [qualifyModifier]
  split
  · intro result; exact ((FactStatus.and_eq_established_iff _ _).mp result).2
  · intro result; cases result
private theorem positive_modifier_requires_base [DecidableEq Q]
    (r : Option (ModifierRule Q Facts)) (action : CnLaw.Semantics.Shared.ActionVocabulary.Action)
    (qualifier : Q) (base : FactStatus) (facts : Facts) :
    qualifyModifier r action qualifier base facts = .established → base = .established := by
  cases r with
  | none => intro result; cases result
  | some r =>
    simp only [qualifyModifier]
    split
    · intro result; exact ((FactStatus.and_eq_established_iff _ _).mp result).1
    · intro result; cases result
private theorem positive_or (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

end FlowContracts

private structure PositiveFlow where
  mayEstablish : Bool := true
  guards : Array Name := #[]
  hasOpaque : Bool := false
  deriving Repr
private def alternatives (a b : PositiveFlow) : PositiveFlow :=
  if !a.mayEstablish then b else if !b.mayEstablish then a else
    ⟨true,a.guards.filter b.guards.contains,a.hasOpaque || b.hasOpaque⟩
private def conjuncts (a b : PositiveFlow) : PositiveFlow :=
  ⟨a.mayEstablish && b.mayEstablish,(a.guards ++ b.guards).foldl (fun acc n => if acc.contains n then acc else acc.push n) #[],a.hasOpaque || b.hasOpaque⟩
private def directFacet (rule : Expr) : Option Name := do
  guard (rule.isAppOf ``Option.some)
  let value := rule.getAppArgs.back!
  guard (value.isAppOf ``CnLaw.LegalModel.expected)
  value.getAppArgs.back!.constName?
private def positiveFlow (fuel : Nat) (value : Expr) : StateRefT Nat MetaM PositiveFlow := do
  let remaining ← get
  if remaining == 0 then return { hasOpaque := true }
  set (remaining - 1)
  match fuel with
  | 0 => return { hasOpaque := true }
  | fuel+1 =>
    let e := value.headBeta
    if e.isConstOf ``CnLaw.Organization.FactStatus.established then return {}
    if e.isConstOf ``CnLaw.Organization.FactStatus.undetermined ||
       e.isConstOf ``CnLaw.Organization.FactStatus.negated then return ⟨false,#[],false⟩
    if e.isAppOf ``CnLaw.Semantics.Shared.ActionManners.qualify ||
       e.isAppOf ``CnLaw.Semantics.Shared.ActionManners.qualifyModifier ||
       e.isAppOf ``CnLaw.Semantics.Shared.ActionManners.qualifyDegree then
      let args := e.getAppArgs
      let base ← positiveFlow fuel args[args.size-2]!
      if let some name := directFacet args[args.size-5]! then
        return ⟨base.mayEstablish,base.guards.push name,base.hasOpaque⟩
      return { base with hasOpaque := true }
    if e.isAppOf ``CnLaw.Organization.FactStatus.and then
      let args := e.getAppArgs
      return conjuncts (← positiveFlow fuel args[args.size-2]!) (← positiveFlow fuel args.back!)
    if e.isAppOf ``CnLaw.Organization.FactStatus.or || e.isAppOf ``ite then
      let args := e.getAppArgs
      return alternatives (← positiveFlow fuel args[args.size-2]!) (← positiveFlow fuel args.back!)
    match e with
    | .letE _ _ value body _ => positiveFlow fuel (body.instantiate1 value)
    | .mdata _ body => positiveFlow fuel body
    | _ =>
      if let some unfolded ← Meta.unfoldDefinition? e then
        if unfolded != e then return ← positiveFlow fuel unfolded
      if e.isAppOf ``Prod.snd || e.isAppOf ``Prod.fst || (match e with | .proj .. => true | _ => false) then
        let reduced ← Meta.whnf e
        if reduced != e then return ← positiveFlow fuel reduced
      return { hasOpaque := true }

/-- 工具分析的局部心跳边界；不提高正式证明预算，不吞用户中断。
局部执行消耗仍计入外层发现命令的总预算，不能把该边界当作全命令豁免。 -/
def CnLawNormVerify.withPositiveFlowBudget (limit : Nat) (action : MetaM Json) : MetaM Json :=
  tryCatchRuntimeEx
    (Core.withCurrHeartbeats <| withTheReader Core.Context (fun context =>
      { context with maxHeartbeats := (if context.maxHeartbeats == 0 then max 1 limit
          else min context.maxHeartbeats (max 1 limit)) }) action)
    (fun exception => do
      return Json.mkObj [("mayEstablish",toJson true),("opaque",toJson true),
        ("analysisStatus",toJson "unavailable"),
        ("failureKind",toJson (if exception.isMaxHeartbeat then "heartbeatBudget"
          else if exception.isMaxRecDepth then "recursionBudget" else "unsupportedExpression")),
        ("requiredFacets",toJson ([] : List String))])

/-- 每模型共享节点预算，避免小型共享表达式被重复展开为指数规模。 -/
private def modelPositiveFlow (decl : Name) : MetaM Json :=
  CnLawNormVerify.withPositiveFlowBudget 2000000 do
    let expected ← Meta.mkAppM ``LegalModel.expected #[mkConst decl]
    Meta.lambdaTelescope (← Meta.whnf expected) fun _ body => do
      let (result,remaining) ← (positiveFlow 64 body).run 512
      return Json.mkObj [("mayEstablish",toJson result.mayEstablish),
        ("opaque",toJson result.hasOpaque),("budgetExhausted",toJson (remaining == 0)),
        ("analysisStatus",toJson "boundedStructuralAnalysis"),
        ("requiredFacets",toJson ((result.guards.map Name.toString).toList.mergeSort (· ≤ ·)))]

private def literalList (value : Expr) : MetaM (Array Expr) := do
  let mut value := value
  let mut result := #[]
  while true do
    let reduced ← Meta.whnf value
    if reduced.isAppOf ``List.nil then return result
    unless reduced.isAppOf ``List.cons do throwError "expected a closed literal list"
    let args := reduced.getAppArgs
    result := result.push args[1]!
    value := args[2]!
  return result

private unsafe def mappingEntries (entries : Expr) (many : Bool) : MetaM (List Json) := do
  let mut result := []
  for entry in ← literalList entries do
    let pair ← Meta.whnf entry
    unless pair.isAppOf ``Prod.mk do throwError "expected a typed mapping pair"
    let args := pair.getAppArgs
    let text ← Meta.evalExpr String (mkConst ``String) args[args.size-2]!
    let values ← if many then literalList args.back! else pure #[args.back!]
    let mut meanings : List String := []
    for value in values do meanings := meanings ++ [← normalizedType value]
    result := result ++ [Json.mkObj [("term",toJson text),("values",toJson meanings)]]
  return result

/-- 由真实依赖类型发现名称，不依赖可删除的标记，也不从声明拼写猜类别。 -/
private unsafe def discoverNameRegistries (env : Environment) : MetaM Unit := do
  for (decl,info) in env.constants.toList do
    let some index := env.getModuleIdxFor? decl | continue
    let moduleName := env.header.moduleNames[index]!.toString
    unless moduleName.startsWith "CnLaw.Semantics." do continue
    let type ← Meta.whnf info.type
    let nominal := type.isAppOf ``LegalModel.NominalVocabulary
    let identity := type.isAppOf ``CnLaw.Organization.IdentityNames
    unless nominal || identity do continue
    let some owner := type.getAppArgs.back?.bind Expr.constName? | continue
    let reading ← Meta.evalExpr (CnLaw.Interpretation.Reading SourceText)
      (mkApp (mkConst ``CnLaw.Interpretation.Reading) (mkConst ``SourceText))
      (← Meta.mkAppM ``LegalModel.reading #[mkConst owner])
    let domain := type.getAppArgs[0]!
    let entries ← if nominal then
      mappingEntries (← Meta.mkAppM ``LegalModel.NominalVocabulary.entries #[mkConst decl]) false
    else do
      let names ← Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
        (← Meta.mkAppM ``CnLaw.Organization.IdentityNames.names #[mkConst decl])
      let value ← normalizedType (← Meta.mkAppM ``LegalModel.expected #[mkConst owner])
      pure (names.map fun name => Json.mkObj [("term",toJson name),("values",toJson [value])])
    let valid ← Meta.evalExpr Bool (mkConst ``Bool)
      (← Meta.mkAppM (if nominal then ``LegalModel.NominalVocabulary.sourceTermsPresent
                     else ``CnLaw.Organization.IdentityNames.sourceTermsPresent) #[mkConst decl])
    let origins ← modelMeaningReferences (← getConstInfo owner)
    let joiners ← Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
      (mkConst ``CnLaw.Semantics.Shared.NominalLanguage.joiners)
    IO.println (Json.mkObj (identityFields reading.source.provision.law ++ [
      ("kind",toJson "name_registry"),("module",toJson moduleName),("declaration",toJson decl.toString),
      ("target",toJson owner.toString),("domain",toJson (← normalizedType domain)),
      ("nameKind",toJson (if nominal then "nominal" else "organization")),
      ("source",sourceJson reading.source),("reading",readingJson reading),
      ("sourceTermsPresent",toJson valid),("entries",toJson entries),("joiners",toJson joiners),
      ("originReferences",toJson (origins.map Name.toString)),
      ("edition",toJson reading.source.provision.edition),
      ("article",articleJson reading.source.provision.article),
      ("suffix",articleSuffixJson reading.source.provision.article),
      ("paragraph",toJson reading.source.provision.paragraph),
      ("quotation",toJson reading.source.quotation)])).compress

unsafe def discoverNormVerify : MetaM Unit := do
  let env ← getEnv
  discoverNameRegistries env
  for i in [:env.header.moduleNames.size] do
    for decl in editionFamilyTag.ext.getModuleEntries env i do
      let names ← Meta.evalExpr (List CnLaw.Edition.NamedReference)
        (mkApp (mkConst ``List [0]) (mkConst ``CnLaw.Edition.NamedReference))
        (← Meta.mkAppM ``CnLaw.Edition.Family.namedReferences #[mkConst decl])
      let rows := names.map (fun n => Json.mkObj [("law", toJson n.reference.instrument),
        ("edition", toJson n.reference.key), ("title", toJson n.title)])
      IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "edition_family"),
        ("names", toJson rows)]).compress
    let mut directModels : Array Name := #[]
    let mut mappings : Array (Name × Name) := #[]
    let mut projections : Array (Name × Name) := #[]
    let mut organizationActors : Array (Name × Name) := #[]
    let mut mappedText : Array (Name × Json) := #[]
    for decl in modelTag.ext.getModuleEntries env i do
      let info ← getConstInfo decl
      let ty ← Meta.whnf info.type
      if ty.isAppOf ``LegalModel then
        directModels := directModels.push decl
        continue
      if ty.isAppOf ``LegalModel.Versioned then
        let lineage ← Meta.evalExpr (List ReviewedProvisionChange)
          (mkApp (mkConst ``List [0]) (mkConst ``ReviewedProvisionChange))
          (← Meta.mkAppM ``LegalModel.Versioned.lineage #[mkConst decl])
        let endpoint := fun (p : PositionedSource) =>
          Json.mkObj (identityFields p.source.provision.law ++ [
            ("edition", toJson p.source.provision.edition),
            ("corpus", toJson p.position.corpusId), ("sha256", toJson p.position.sha256),
            ("article", articleJson p.position.article), ("suffix", articleSuffixJson p.position.article),
            ("path", toJson p.position.path), ("quotation", toJson p.source.quotation)])
        let changes := lineage.map fun change => Json.mkObj [
          ("event", toJson change.event.id), ("before", toJson (change.before.map endpoint)),
          ("after", toJson (change.after.map endpoint))]
        IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
          ("declaration", toJson decl.toString), ("kind", toJson "versioned_lineage"),
          ("changes", toJson changes)]).compress
      if ty.isAppOf ``LegalModel.NominalVocabulary then
        continue
      if ty.isAppOf ``LegalModel.EnumerationMapping then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          mappings := mappings.push (target, decl)
          let terms ← Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
            (← Meta.mkAppM ``LegalModel.EnumerationMapping.terms #[mkConst decl])
          let entries ← mappingEntries (← Meta.mkAppM ``LegalModel.EnumerationMapping.entries #[mkConst decl]) true
          let element ← Meta.whnf ty.getAppArgs[0]!
          mappedText := mappedText.push (target, Json.mkObj [("mapping",toJson decl.toString),
            ("kind",toJson "enumeration"),("terms",toJson terms),("entries",toJson entries),
            ("domain",toJson (← normalizedType element)),
            ("semanticRole",toJson (if element.isConstOf ``CnLaw.Semantics.Shared.ActionVocabulary.Action ||
                                   element.constName?.any (actionTypeTag.hasTag env)
                                   then "action" else "unspecified"))])
        continue

      if ty.isAppOf ``CnLaw.Organization.IdentityNames ||
          ty.isAppOf ``CnLaw.Organization.OrganizationReferences ||
          ty.isAppOf ``CnLaw.Organization.IdentityDistinction then
        let kind := if ty.isAppOf ``CnLaw.Organization.IdentityNames then "organization_mapping"
          else if ty.isAppOf ``CnLaw.Organization.OrganizationReferences then "organization_reference"
          else "organization_distinction"
        let target := ty.getAppArgs.back?.bind Expr.constName?
        if ty.isAppOf ``CnLaw.Organization.IdentityNames then
          if let some name := target then
            let terms ← Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
              (← Meta.mkAppM ``CnLaw.Organization.IdentityNames.textTerms #[mkConst decl])
            mappedText := mappedText.push (name, Json.mkObj [("mapping",toJson decl.toString),
              ("kind",toJson "organization"),("terms",toJson terms)])
        IO.println (Json.mkObj [("module",toJson env.header.moduleNames[i]!.toString),
          ("declaration",toJson decl.toString),("kind",toJson kind),
          ("target",toJson (target.map Name.toString))]).compress
        continue

      let kind := match info with | .inductInfo _ => "model_type" | _ => "model"
      let row := Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson kind)]
      IO.println row.compress
    for decl in organizationTag.ext.getModuleEntries env i do
      let ty ← Meta.whnf (← getConstInfo decl).type
      if ty.isAppOf ``CnLaw.Organization.IdentityNames then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          let actor ← Meta.evalExpr Bool (mkConst ``Bool)
            (← Meta.mkAppM ``CnLaw.Organization.IdentityNames.sourceSubject #[mkConst decl])
          if actor then organizationActors := organizationActors.push (target, decl)
    for decl in projectionTag.ext.getModuleEntries env i do
      let ty ← Meta.whnf (← getConstInfo decl).type
      if ty.isConstOf ``LegalModel.HistoricalQuotationProjection then
        let sources ← Meta.evalExpr (List SourceText)
          (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
          (← Meta.mkAppM ``LegalModel.HistoricalQuotationProjection.sources #[mkConst decl])
        let anchors := sources.map fun source =>
          let p := source.provision
          Json.mkObj (identityFields p.law ++ [("edition",toJson p.edition),
            ("article",articleJson p.article),("suffix",articleSuffixJson p.article),
            ("paragraph",toJson p.paragraph),("quotation",toJson source.quotation)])
        IO.println (Json.mkObj [("module",toJson env.header.moduleNames[i]!.toString),
          ("declaration",toJson decl.toString),("kind",toJson "historical_projection"),
          ("sources",toJson anchors)]).compress
        continue
      if ty.isAppOf ``LegalModel.EnumerationProjection then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          projections := projections.push (target, decl)
    for decl in sourceTag.ext.getModuleEntries env i do
      let source ← Meta.evalExpr SourceText (mkConst ``SourceText) (mkConst decl)
      let p := source.provision
      let row := Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "source"),
        ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      IO.println row.compress
    for decl in directModels do
      let info ← getConstInfo decl
      let direct := true
      -- A direct list-valued model has the same comparison shape as a former scope binding.
      -- Classify by inferred type, not its declaration name or legal domain.
      let ty ← Meta.whnf info.type
      let meaning ← Meta.whnf ty.getAppArgs[0]!
      let listModel := meaning.isAppOf ``List
      -- Normalize type aliases even under List and qualify names so duplicate
      -- detection cannot be bypassed by a new spelling of the same type.
      let normalized ← Meta.reduceAll meaning
      let meaningType := (← withOptions (fun o => o.setBool `pp.fullNames true) (Meta.ppExpr normalized)).pretty
      let provisionProjection := ``LegalModel.provision
      let quotationProjection := ``LegalModel.quotation
      let p ← Meta.evalExpr Provision (mkConst ``Provision) (← Meta.mkAppM provisionProjection #[mkConst decl])
      let q ← Meta.evalExpr String (mkConst ``String) (← Meta.mkAppM quotationProjection #[mkConst decl])
      let supportingProjection := ``LegalModel.supporting
      let supporting ← Meta.evalExpr (List SourceText) (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
          (← Meta.mkAppM supportingProjection #[mkConst decl])
      let completenessProjection := ``LegalModel.readingCompleteness
      let completeness ← Meta.evalExpr (Option Bool) (mkApp (mkConst ``Option [0]) (mkConst ``Bool))
          (← Meta.mkAppM completenessProjection #[mkConst decl])
      let readingState := match completeness with
        | none => "missing"
        | some false => "incomplete"
        | some true => "declared"
      let supportingJson := supporting.map fun source =>
        let p := source.provision
        Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
          ("edition", toJson p.edition), ("article", articleJson p.article), ("suffix", articleSuffixJson p.article),
          ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      -- Only the actual normative model body/type supplies legal coverage.
      -- An auxiliary review descriptor may contain arbitrary test inputs.
      let interpretation ← Meta.evalExpr (CnLaw.Interpretation.Reading SourceText)
        (mkApp (mkConst ``CnLaw.Interpretation.Reading) (mkConst ``SourceText))
        (← Meta.mkAppM ``LegalModel.reading #[mkConst decl])
      let used ← modelMeaningReferences info
      let actualReferences ← meaningClosure env used
      let shape ← semanticShape meaning
      let resultFlow ← if shape == "judgment" then modelPositiveFlow decl else pure Json.null
      let mut modelRefs : Array Name := #[]
      let mut typeRefs : Array Name := #[]
      for ref in used do
        match env.find? ref with
        | some (.inductInfo _) =>
          if modelTag.hasTag env ref && !typeRefs.contains ref then
            typeRefs := typeRefs.push ref
        | some (.ctorInfo c) =>
          if modelTag.hasTag env c.induct && !typeRefs.contains c.induct then
            typeRefs := typeRefs.push c.induct
        | some (.defnInfo d) =>
          if modelTag.hasTag env ref && !modelRefs.contains ref then
            modelRefs := modelRefs.push ref
            for t in d.type.getUsedConstants do
              if modelTag.hasTag env t &&
                  (match env.find? t with | some (.inductInfo _) => true | _ => false) &&
                  !typeRefs.contains t then
                typeRefs := typeRefs.push t
        | _ => pure ()
      -- Marked record/inductive fields are part of the representation too.
      -- Follow only marked types, never treat a shared type as a duplicate judgment.
      let mut typeIndex := 0
      while typeIndex < typeRefs.size do
        let name := typeRefs[typeIndex]!
        if let some (.inductInfo induct) := env.find? name then
          for ctor in induct.ctors do
            if let some (.ctorInfo c) := env.find? ctor then
              for t in c.type.getUsedConstants do
                if modelTag.hasTag env t &&
                    (match env.find? t with | some (.inductInfo _) => true | _ => false) &&
                    !typeRefs.contains t then
                  typeRefs := typeRefs.push t
        typeIndex := typeIndex + 1
      -- A direct model may define its judgment inline, without a separately named function.
      if direct && modelRefs.isEmpty then
        modelRefs := #[decl]
        IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
          ("declaration", toJson decl.toString), ("kind", toJson "model")]).compress
      let mut coveredRefs := modelRefs
      let mut ci := 0
      while ci < coveredRefs.size do
        let ref := coveredRefs[ci]!
        ci := ci + 1
        if let some d := env.find? ref then
          for r in ← modelMeaningReferences d do
            if modelTag.hasTag env r && !coveredRefs.contains r then
              if let some j := env.getModuleIdxFor? r then
                if env.header.moduleNames[j]! == env.header.moduleNames[i]! then
                  coveredRefs := coveredRefs.push r
      let row := Json.mkObj (identityFields p.law ++ [("interpretation",readingJson interpretation),
        ("semanticShape",toJson shape),("resultFlow",resultFlow),("meaningReferences",toJson (actualReferences.map Name.toString)),
        ("coveredModels", toJson (coveredRefs.map Name.toString)), ("directModel", toJson direct), ("mappedText", toJson ((mappedText.filter (fun m => m.1 == decl)).map Prod.snd)), ("validityEvent", toJson (validityEventTag.hasTag env decl)), ("meaningType", toJson meaningType), ("reading", toJson readingState), ("normDeferralRequest", toJson (normVerificationDeferralTag.getParam? env decl)), ("models", toJson (modelRefs.map Name.toString)), ("enumerationMappings", toJson ((mappings.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("enumerationProjections", toJson ((projections.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("organizationActorProjections", toJson ((organizationActors.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("modelTypes", toJson (typeRefs.map Name.toString)), ("supporting", toJson supportingJson), ("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson (if listModel then "scope" else "value")),
        ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph), ("quotation", toJson q)])
      IO.println row.compress
