import CnLaw.Kernel.Interpretation.Model
import CnLaw.Kernel.Source.LexicalIndex
import CnLaw.Kernel.Source.StructuredProjection
import CnLaw.Kernel.Temporal.TemporalValidity
import CnLaw.Kernel.Entity.OrganizationIdentity
import Lean.Meta.AppBuilder
import Lean.AddDecl
import Lean.ResolveName
import Lean.Attributes

/-! 模型作者声明的法源绑定属性。仅标记已有类型化绑定，不加载抽取数据。 -/
namespace CnLaw.LawSource
open Lean

/-- 明确声明待形式化的法源；此标记不要求已有 Norm 或已完成模型。 -/
initialize sourceTag : TagAttribute ←
  registerTagAttribute `legal_source "标记原文法源对象" fun decl => do
    let info ← getConstInfo decl
    unless info.type.isConstOf ``SourceText do
      throwError "@[legal_source] requires SourceText: {decl}"

end CnLaw.LawSource

namespace CnLaw.LegalModel
open Lean

/-- 实质法律模型的作者声明。LegalModel 类型直接携带解释和法源，发现器自动识别关联；实际参与法律表述或对照的归纳类型及其他实质定义同样供覆盖审计。 -/
initialize modelTag : TagAttribute ←
  registerTagAttribute `legal_model "标记待绑定法源的实质法律模型" fun decl => do
    let info ← getConstInfo decl
    unless (match info with | .defnInfo _ | .inductInfo _ => true | _ => false) do
      throwError "@[legal_model] requires a model definition or inductive model type: {decl}"

/-- 机关身份或类别的法源名称映射。发现器加载所有标记的候选，
实际归属与引用由编译后的类型和模型判断核对。 -/
initialize organizationTag : TagAttribute ←
  registerTagAttribute `legal_organization "标记具体机关或机关类别的名称映射" fun decl => do
    let info ← getConstInfo decl
    unless info.type.isAppOf ``CnLaw.Organization.IdentityNames do
      throwError "@[legal_organization] requires an IdentityNames declaration: {decl}"

/-- 有限法律角色的机关引用投影；与既有原文列举映射绑定。 -/
initialize organizationUseTag : TagAttribute ←
  registerTagAttribute `legal_organization_use "标记原文映射对共同机关定义的复用" fun decl => do
    let info ← getConstInfo decl
    unless info.type.isAppOf ``CnLaw.Organization.OrganizationReferences do
      throwError "@[legal_organization_use] requires OrganizationReferences: {decl}"

/-- 只在确有独立法源区别两个同名实体时登记。 -/
initialize organizationDistinctionTag : TagAttribute ←
  registerTagAttribute `legal_organization_distinction "标记同名不同机关的法源区别" fun decl => do
    let info ← getConstInfo decl
    unless info.type.isAppOf ``CnLaw.Organization.IdentityDistinction do
      throwError "@[legal_organization_distinction] requires IdentityDistinction: {decl}"

/-- 作者声明明列归纳类型是法律行为类别，用于共享动作适配核验。 -/
initialize actionTypeTag : TagAttribute ←
  registerTagAttribute `legal_action "标记实质法律动作表示类型" fun decl => do
    let info ← getConstInfo decl
    unless (match info with | .inductInfo _ => true | _ => false) do
      throwError "@[legal_action] requires an inductive type: {decl}"

/-- 明列归纳类型不是行为类别（如机关、对象、数量、条件）；不免除法源绑定。 -/
initialize nonActionTypeTag : TagAttribute ←
  registerTagAttribute `legal_non_action "标记非动作的实质法律表示类型" fun decl => do
    let info ← getConstInfo decl
    unless (match info with | .inductInfo _ => true | _ => false) do
      throwError "@[legal_non_action] requires an inductive type: {decl}"

/-- 法条明示的效力事件（按版本及局部范围），不是每个普通规则都要声明。 -/
initialize validityEventTag : TagAttribute ←
  registerTagAttribute `legal_validity_event "标记法源与解释绑定的效力事件模型" fun decl => do
    let info ← getConstInfo decl
    unless (match info with | .defnInfo _ => true | _ => false) do
      throwError "@[legal_validity_event] requires a LegalModel definition: {decl}"

/-- 标记一部规范文件的唯一版别身份关联；既可在共享 Editions，也可在同一专题文件。 -/
initialize editionFamilyTag : TagAttribute ←
  registerTagAttribute `legal_edition_family "标记统一法律版别身份" fun decl => do
    let info ← getConstInfo decl
    unless info.type.isAppOf ``CnLaw.Edition.Family do
      throwError "@[legal_edition_family] requires a direct Edition.Family declaration: {decl}"

/-- AI: Read aliases from the open edition registry, not from an exhaustive
set of constructors. The same authored rows supply the runtime keys. -/
partial def registeredEditionAliasNames (rows : Expr) : CoreM (List Name) := do
  if rows.isAppOfArity ``List.nil 1 then return []
  unless rows.isAppOfArity ``List.cons 3 do
    throwError "expected a generated edition registry list"
  let args := rows.getAppArgs
  let entry := args[1]!
  let some editionKeyName := entry.getAppArgs[2]?.bind Expr.constName? |
    throwError "expected a named edition key in the generated registry"
  return editionKeyName :: (← registeredEditionAliasNames args[2]!)

/-- 从已有版别选择类型生成可读的点号构造，不声明第二份范围。
AI: 对经注册的开放键或旧枚举生成属于实际集合的名称；不改变成员证明。 -/
initialize editionSelectionTag : TagAttribute ←
  registerTagAttribute `edition_selection "为实际版别集合生成有限构造"
    (applicationTime := .afterCompilation) fun decl => do
    let info ← getConstInfo decl
    let some body := info.value? | throwError "edition_selection requires a Selection alias"
    unless body.isAppOf ``CnLaw.Edition.Selection do
      throwError "edition_selection requires an explicit Edition.Selection alias"
    let args := body.getAppArgs
    let some identity := args[0]?.bind Expr.constName? |
      throwError "edition_selection requires a named identity type"
    let scope := args[1]!
    let ci ← getConstInfo identity
    let aliases ← match ci with
      | .inductInfo identityInfo => do
        for ctor in identityInfo.ctors do
          let ctorInfo ← getConstInfoCtor ctor
          if ctorInfo.numFields != 0 || ctorInfo.numParams != 0 then
            throwError "edition_selection requires unparameterized identity constructors"
        pure identityInfo.ctors
      | _ => do
        let registry ← getConstInfo (identity.str "registeredKeys")
        let some rows := registry.value? | throwError "edition_selection requires a registry definition"
        registeredEditionAliasNames rows
    for ctor in aliases do
      let result ← (do
        let value := mkConst ctor
        let fn := mkApp3 (mkConst ``CnLaw.Edition.select) args[0]! scope value
        let goal ← Meta.mkAppM ``Membership.mem #[scope, value]
        let inst ← Meta.synthInstance (mkApp (mkConst ``Decidable) goal)
        let test := mkApp2 (mkConst ``decide) goal inst
        let reduced ← Meta.withTransparency .all (Meta.whnf test)
        if reduced.isConstOf ``Bool.false then return none
        unless reduced.isConstOf ``Bool.true do
          throwError "edition_selection requires a closed, decidable edition set: {reduced}"
        let proof ← Meta.mkDecideProof goal
        return some (mkApp fn proof)
        : MetaM (Option Expr)).run'
      if let some value := result then
        let name := decl.str ctor.getString!
        let declaration : Declaration := .defnDecl {
          name, levelParams := info.levelParams, type := mkConst decl, value,
          hints := .regular 0, safety := .safe }
        addDecl declaration
        compileDecl declaration

/-- 特定条文变迁（而非整部法律的版别替代）使用已登记的前后定位。 -/
initialize provisionChangeTag : TagAttribute ←
  registerTagAttribute `legal_provision_change "标记法源与解释绑定的条文变迁模型" fun decl => do
    let info ← getConstInfo decl
    unless (match info with | .defnInfo _ => true | _ => false) do
      throwError "@[legal_provision_change] requires a LegalModel definition: {decl}"

/-- 标记由生成入口注入真实抽取的核验描述，不是法律模型或法律辅助判断。
具体类型及其确切模型关联由架构核验验证。 -/
initialize projectionTag : TagAttribute ←
  registerTagAttribute `norm_projection "标记独立抽取核验的类型化专题描述" fun decl => do
    let info ← getConstInfo decl
    unless (match info with | .defnInfo _ => true | _ => false) do
      throwError "@[norm_projection] requires a review descriptor definition: {decl}"

/-- 申请暂缓独立规范对照，不修改法律模型或法源。
仅有标记不产生豁免；核验入口须独立确认维护者已批准这个确切声明及修订。 -/
syntax (name := norm_verify_defer) "norm_verify_defer " str : attr

initialize normVerificationDeferralTag : ParametricAttribute String ←
  registerParametricAttribute {
    name := `norm_verify_defer
    descr := "申请暂缓特定法律模型的 NormVerify 检查（不代表批准）"
    getParam := fun decl stx => do
      let info ← getConstInfo decl
      unless (match info with | .defnInfo _ => info.type.isAppOf ``CnLaw.LegalModel | _ => false) do
        throwError "@[norm_verify_defer] requires a direct LegalModel definition: {decl}"
      match stx with
      | `(attr| norm_verify_defer $reason:str) =>
        let explanation := reason.getString
        if explanation.trimAscii.isEmpty then
          throwError "@[norm_verify_defer] requires a nonempty reason: {decl}"
        return explanation
      | _ => throwError "expected @[norm_verify_defer \"reason\"]"
  }

/-- 明确分类不承载具体法律判断的辅助定义，并保留人工可审阅的理由。
不能用此标记将实质法律模型排除在法源及解释关联之外。 -/
syntax (name := legal_auxiliary) "legal_auxiliary " str : attr

initialize auxiliaryTag : ParametricAttribute String ←
  registerParametricAttribute {
    name := `legal_auxiliary
    descr := "标记非实质法律模型的辅助定义及分类理由"
    getParam := fun decl stx => do
      let info ← getConstInfo decl
      unless (match info with | .defnInfo _ | .inductInfo _ | .thmInfo _ | .ctorInfo _ => true | _ => false) do
        throwError "@[legal_auxiliary] requires a definition, inductive type, constructor or theorem: {decl}"
      match stx with
      | `(attr| legal_auxiliary $reason:str) =>
        let explanation := reason.getString
        if explanation.trimAscii.isEmpty then
          throwError "@[legal_auxiliary] requires a nonempty reason: {decl}"
        return explanation
      | _ => throwError "expected @[legal_auxiliary \"reason\"]"
  }

/-- AI: Read declaration names derived from closed, kernel-reducible metadata.
Do not evaluate author code with the native compiler to produce proof artifacts. -/
private def versionedCaseLabel (label : Expr) : MetaM String := do
  let literal ← Meta.whnf label
  if let some s := Meta.getStringValue? literal then return s
  let mut chars := mkApp (mkConst ``String.toList) label
  let mut value := ""
  for _ in [:512] do
    chars ← Meta.whnf chars
    if chars.isAppOfArity ``List.nil 1 then return value
    unless chars.isAppOfArity ``List.cons 3 do
      throwError "case name must reduce to closed text"
    let fields := chars.getAppArgs
    let code ← Meta.whnf (mkApp (mkConst ``Char.toNat) fields[1]!)
    match code with
    | .lit (.natVal n) => value := value.push (Char.ofNat n)
    | _ => throwError "case name contains a character that cannot be reduced"
    chars := fields[2]!
  throwError "case name must be shorter than 512 characters"

/-- 内部案例名由同一个版本化模型生成策略确定，作者无需维护索引。 -/
private initialize versionedCaseNameCache :
    SimplePersistentEnvExtension (Name × Array Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun names entry => names.insert entry.1 entry.2
    addImportedFn := mkStateFromImportedEntries (fun names entry => names.insert entry.1 entry.2) {} }

private def versionedCaseNames (decl : Name) : AttrM (Array Name) := do
  if let some names := (versionedCaseNameCache.getState (← getEnv)).find? decl then
    return names
  let count ← (do
    let expr ← Meta.mkAppM ``LegalModel.Versioned.ruleCount #[mkConst decl]
    let reduced ← Meta.whnf expr
    match reduced with
    | .lit (.natVal n) => pure n
    | _ => throwError "cannot reduce version case count {reduced}"
    : MetaM Nat).run'
  let labels ← (do
    let expr ← Meta.mkAppM ``LegalModel.Versioned.projectionNames #[mkConst decl]
    let mut labels : Array String := #[]
    let mut rest := expr
    for _ in [:count] do
      rest ← Meta.whnf rest
      if rest.isAppOf ``List.nil then break
      unless rest.isAppOf ``List.cons do throwError "cannot reduce version case names"
      let value ← Meta.withTransparency .all (versionedCaseLabel rest.getAppArgs[1]!)
      labels := labels.push value
      rest := rest.getAppArgs[2]!
    pure labels
    : MetaM (Array String)).run'
  return (Array.range count).map fun i =>
    let label := labels[i]?.getD ""
    if label.isEmpty then decl.str s!"case{i}" else decl.getPrefix.str label

/-- 将标准 Lean 版本化模型声明标记为实质模型，并产生可核验的具名案例投影。
投影均为安全定义，不生成法律规则、定理或公理；不依赖全国抽取。 -/
initialize versionedModelTag : TagAttribute ←
  registerTagAttribute `legal_versioned_model "标记统一版本化法律模型"
    (applicationTime := .afterCompilation) fun decl => do
    let info ← getConstInfo decl
    unless info.type.isAppOf ``LegalModel.Versioned do
      throwError "@[legal_versioned_model] requires a Versioned definition: {decl}"
    let cases ← versionedCaseNames decl
    let countProof := mkPrivateName (← getEnv) (decl.str "checkedRuleCount")
    let countType ← (do
      let actual ← Meta.mkAppM ``LegalModel.Versioned.ruleCount #[mkConst decl]
      Meta.mkEq (mkNatLit cases.size) actual
      : MetaM Expr).run'
    let countValue ← (Meta.mkEqRefl (mkNatLit cases.size)).run'
    let declaration : Declaration := .thmDecl {
      name := countProof, levelParams := info.levelParams, type := countType, value := countValue }
    addDecl declaration
    modelTag.setTag decl
    for i in [:cases.size] do
      let caseName := cases[i]!
      let (type,value) ← (do
        let fn ← Meta.mkAppM ``LegalModel.Versioned.caseAt #[mkConst decl, mkNatLit i]
        let base := mkNatLit (i + 1)
        let mut smallProof := mkApp (mkConst `Nat.le.refl) base
        for _ in [i + 1:cases.size] do
          smallProof ← Meta.mkAppM `Nat.le.step #[smallProof]
        let bound ← Meta.mkAppM ``Nat.le_of_eq #[mkConst countProof]
        let proof ← Meta.mkAppM ``Nat.lt_of_lt_of_le #[smallProof, bound]
        let value := mkApp fn proof
        pure ((← Meta.inferType value),value)
        : MetaM (Expr × Expr)).run'
      let declaration : Declaration := .defnDecl {
        name := caseName, levelParams := info.levelParams, type, value,
        hints := .regular 0, safety := .safe }
      addDecl declaration
      compileDecl declaration
      modelTag.setTag caseName
    modifyEnv fun env => versionedCaseNameCache.addEntry env (decl, cases)

/-- 映射模板只自动复用给同一法律、精确同文且模型值定义等价的案例。
作者只声明版本化模型和一次术语映射；变更文本或模型值须另行声明。
若模板附带 OrganizationReferences，则同步复用其类别引用。 -/
syntax (name := legal_versioned_mapping) "legal_versioned_mapping " ident : attr

private def versionedMappingTarget (decl : Name) : AttrM (Name × Option Name) := do
  let info ← getConstInfo decl
  if info.type.isAppOf ``LegalModel.EnumerationMapping then return (decl,none)
  if info.type.isAppOf ``CnLaw.Organization.OrganizationReferences then
    let some mapping := info.type.getAppArgs.back?.bind Expr.constName? |
      throwError "versioned organization mapping requires a named enumeration mapping"
    return (mapping,some decl)
  throwError "legal_versioned_mapping requires EnumerationMapping or OrganizationReferences: {decl}"

private def deriveVersionedMappings (decl group : Name) : AttrM Unit := do
  unless versionedModelTag.hasTag (← getEnv) group do
    throwError "legal_versioned_mapping requires a marked versioned model: {group}"
  unless ((← getEnv).getModuleIdxFor? group).isNone do
    throwError "declare shared mapping with its versioned model, not in an importing module: {group}"
  let (seed,refs) ← versionedMappingTarget decl
  let mappingInfo ← getConstInfo seed
  let some seedModel := mappingInfo.type.getAppArgs.back?.bind Expr.constName? |
    throwError "versioned mapping requires a named seed model: {seed}"
  let α := mappingInfo.type.getAppArgs[0]!
  let mut matched := false
  for caseName in ← versionedCaseNames group do
    let candidate ← (do
      let target := mkConst caseName
      let original := mkConst seedModel
      let same (field : Name) := do
        let a ← Meta.mkAppM field #[target]
        let b ← Meta.mkAppM field #[original]
        Meta.withTransparency .all (Meta.isDefEq a b)
      let targetProvision ← Meta.mkAppM ``LegalModel.provision #[target]
      let originalProvision ← Meta.mkAppM ``LegalModel.provision #[original]
      let a ← Meta.mkAppM ``CnLaw.LawSource.Provision.law #[targetProvision]
      let b ← Meta.mkAppM ``CnLaw.LawSource.Provision.law #[originalProvision]
      unless ← Meta.withTransparency .all (Meta.isDefEq a b) do return none
      unless ← same ``LegalModel.quotation do return none
      unless ← same ``LegalModel.expected do return none
      let expected ← Meta.mkAppM ``LegalModel.expected #[original]
      let proof ← Meta.mkEqRefl expected
      let value ← Meta.mkAppOptM ``LegalModel.EnumerationMapping.rebind
        #[some α,some original,some target,some (mkConst seed),some proof]
      return some ((← Meta.inferType value),value)
      : MetaM (Option (Expr × Expr))).run'
    if let some (type,value) := candidate then
      matched := true
      if caseName == seedModel then continue
      let name := caseName.str "sharedMapping"
      if (← getEnv).contains name then
        let previous ← getConstInfo name
        let same ← (do
          let a ← Meta.mkAppM ``LegalModel.EnumerationMapping.entries #[mkConst name]
          let b ← Meta.mkAppM ``LegalModel.EnumerationMapping.entries #[mkConst seed]
          Meta.withTransparency .all (Meta.isDefEq a b) : MetaM Bool).run'
        unless same do throwError "incompatible shared mappings for version case {caseName}; supply a distinct audited model"
        unless previous.type.isAppOf ``LegalModel.EnumerationMapping do
          throwError "reserved shared mapping name {name}"
      else
        let declaration : Declaration := .defnDecl {
          name, levelParams := mappingInfo.levelParams, type, value,
          hints := .regular 0, safety := .safe }
        addDecl declaration
        compileDecl declaration
        modelTag.setTag name
      if let some ref := refs then
        let refName := name.str "organizationRefs"
        let (refType,refValue) ← (do
          let referent ← Meta.mkAppM ``CnLaw.Organization.OrganizationReferences.referent #[mkConst ref]
          let value ← Meta.mkAppOptM ``CnLaw.Organization.OrganizationReferences.mk
            #[some α,some (mkConst caseName),some (mkConst name),some referent]
          pure ((← Meta.inferType value),value) : MetaM (Expr × Expr)).run'
        if (← getEnv).contains refName then
          throwError "duplicate shared organization reference for {caseName}"
        let declaration : Declaration := .defnDecl {
          name := refName, levelParams := mappingInfo.levelParams, type := refType, value := refValue,
          hints := .regular 0, safety := .safe }
        addDecl declaration
        compileDecl declaration
        modelTag.setTag refName
        organizationUseTag.setTag refName
  unless matched do throwError "no exact same-text, same-value version matched mapping {seed}"

initialize versionedMappingTag : ParametricAttribute Name ←
  registerParametricAttribute {
    name := `legal_versioned_mapping
    descr := "同文同义的版本化模型自动复用术语与机关引用映射"
    applicationTime := .afterCompilation
    getParam := fun decl stx => do
      match stx with
      | `(attr| legal_versioned_mapping $group:ident) =>
        let name ← resolveGlobalConstNoOverload group
        deriveVersionedMappings decl name
        pure name
      | _ => throwError "expected @[legal_versioned_mapping versionedModel]"
  }


/-- AI: Derive ordered review bindings from one authored template, requiring the
same instrument, verbatim quotation and typed model value for each target. -/
syntax (name := legal_versioned_components) "legal_versioned_components " ident (" with_review_adapter " ident)? : attr

private def deriveVersionedComponents (template group : Name) (adapter : Option Name) : AttrM Unit := do
  unless versionedModelTag.hasTag (← getEnv) group do
    throwError "ordered review bindings need a declared Versioned model: {group}"
  let info ← getConstInfo template
  unless info.type.isAppOf ``LegalModel.OrderedSourceMapping do
    throwError "ordered review bindings need an OrderedSourceMapping: {template}"
  let binders := info.type.getAppArgs
  let base := binders[1]!
  -- AI: For edition-independent reviews, reuse the template's text proofs.
  -- This fast path is available only when Lean sees the adapter as the identity.
  let adapter ← adapter.filterM fun transform => do
    let identity ← (do
      let fn := mkConst transform
      let ty ← Meta.inferType fn
      Meta.forallTelescopeReducing ty fun args _ =>
        if args.size == 2 then
          Meta.withTransparency .all (Meta.isDefEq (mkAppN fn args) args[0]!)
        else pure false
      : MetaM Bool).run'
    pure !identity
  for caseName in ← versionedCaseNames group do
    let name := match caseName with
      | .str parent label => parent.str (label ++ "Components")
      | _ => caseName.str "components"
    let (type, value) ← (do
      let target := mkConst caseName
      let same (projection : Name) : MetaM Bool := do
        let left ← Meta.mkAppM projection #[target]
        let right ← Meta.mkAppM projection #[base]
        Meta.withTransparency .all (Meta.isDefEq left right)
      let law (model : Expr) : MetaM Expr := do
        Meta.mkAppM ``LawSource.Provision.law #[← Meta.mkAppM ``LegalModel.provision #[model]]
      unless ← Meta.withTransparency .all (Meta.isDefEq (← law target) (← law base)) do
        throwError "review target {caseName} is not in the same legal instrument"
      unless ← same ``LegalModel.quotation do
        throwError "review target {caseName} does not retain the reviewed quotation"
      unless ← same ``LegalModel.expected do
        throwError "review target {caseName} does not retain the typed model"
      let value ← if let some transform := adapter then do
        let entries ← Meta.mkAppM ``LegalModel.OrderedSourceMapping.components #[mkConst template]
        let source ← Meta.mkAppM ``LegalModel.reading #[target]
        let source ← Meta.mkAppM ``CnLaw.Interpretation.Reading.source #[source]
        let entries ← Meta.mkAppM transform #[entries, source]
        let ctor ← Meta.mkAppOptM ``LegalModel.OrderedSourceMapping.mk
          #[none, some target, some binders[2]!, some entries]
        let prove (term : Expr) : MetaM Expr := do
          let .forallE _ goal _ _ ← Meta.whnf (← Meta.inferType term)
            | throwError "ordered review mapping is missing a proof parameter"
          return mkApp term (← Meta.mkDecideProof goal)
        prove (← prove ctor)
      else
        let text ← Meta.mkAppM ``LegalModel.quotation #[base]
        let proof ← Meta.mkEqRefl text
        Meta.mkAppOptM ``LegalModel.OrderedSourceMapping.onSameText
          #[none, none, none, some base, some target, some (mkConst template), some proof]
      pure ((← Meta.inferType value), value)
      : MetaM (Expr × Expr)).run'
    let declaration : Declaration := .defnDecl {
      name, levelParams := info.levelParams, type, value, hints := .regular 0, safety := .safe }
    addDecl declaration
    compileDecl declaration
    modelTag.setTag name

initialize versionedComponentsTag : ParametricAttribute Name ←
  registerParametricAttribute {
    name := `legal_versioned_components
    descr := "generate exact retained review component bindings"
    applicationTime := .afterCompilation
    getParam := fun decl stx => do
      match stx with
      | `(attr| legal_versioned_components $group:ident $[with_review_adapter $adapter:ident]?) =>
        let name ← resolveGlobalConstNoOverload group
        let adapter ← adapter.mapM resolveGlobalConstNoOverload
        deriveVersionedComponents decl name adapter
        pure name
      | _ => throwError "expected @[legal_versioned_components versionedModel]"
  }

end CnLaw.LegalModel

namespace CnLaw.Lexical
open Lean

initialize catalogueTag : TagAttribute ←
  registerTagAttribute `lexical_catalogue "Export lexical definitions from their owning module"
    fun decl => do
      let info ← getConstInfo decl
      unless info.type == mkApp (mkConst ``List [.zero]) (mkConst ``Definition) do
        throwError "expected a list of lexical definitions: {decl}"

end CnLaw.Lexical

namespace CnLaw.Organization
open CnLaw.LegalModel
open CnLaw.Objects (ObjectId)

/-- Declare the role of a named object at the lexical definition. Registration
uses the defining word, never a guess from the spelling or the identifier.
No classification, existence or authority at any date follows from this role. -/
def named (id : ObjectId) : ObjectId := id

/-- AI: Register the exact discovery spelling once, at the shared identity.
It is not evidence about the legal history of the organization's name. -/
syntax (name := indexed_organization_name) "indexed_organization_name " str : attr

open Lean in
initialize indexedOrganizationName : ParametricAttribute String ←
  registerParametricAttribute {
    name := `indexed_organization_name
    descr := "Register a shared organization's exact discovery name"
    getParam := fun decl stx => do
      let info ← getConstInfo decl
      unless info.type.isConstOf ``ObjectId do
        throwError "expected a registered object identity: {decl}"
      match stx with
      | `(attr| indexed_organization_name $name:str) =>
        if name.getString.trimAscii.isEmpty then throwError "expected a nonempty organization name"
        else pure name.getString
      | _ => throwError "expected an organization name"
  }

open Lean in
/-- Only a direct alias may inherit a lexical registration. Do not unfold
computed values or search the environment for equal identifiers. -/
partial def registeredName? (env : Environment) (name : Name) : Option (Name × String) := do
  if let some word := indexedOrganizationName.getParam? env name then return (name, word)
  let some (.defnInfo defn) := env.find? name | none
  let .const target _ := defn.value.consumeMData | none
  registeredName? env target

end CnLaw.Organization
