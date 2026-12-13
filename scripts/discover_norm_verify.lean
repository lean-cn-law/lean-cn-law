import CnLaw.Kernel.LegalModel.Attributes
import Lean

/-! 仅供生成器使用：从已编译的模型环境取得标记声明，不分析 Lean 源文件。 -/
open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel

private def identityFields : LawIdentity → List (String × Json)
  | .registered id => [("registration", toJson "registered"), ("law", toJson id), ("title", toJson "")]
  | .pending key title => [("registration", toJson "pending"), ("law", toJson key), ("title", toJson title)]

unsafe def discoverNormVerify : MetaM Unit := do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let mut directModels : Array Name := #[]
    for decl in modelTag.ext.getModuleEntries env i do
      let info ← getConstInfo decl
      if info.type.isAppOf ``LegalModel then
        directModels := directModels.push decl
        continue
      let row := Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "model")]
      IO.println row.compress
    for decl in sourceTag.ext.getModuleEntries env i do
      let source ← Meta.evalExpr SourceText (mkConst ``SourceText) (mkConst decl)
      let p := source.provision
      let row := Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "source"),
        ("edition", toJson p.edition), ("article", toJson p.article.base),
        ("suffix", toJson p.article.suffix), ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      IO.println row.compress
    for decl in (bindingTag.ext.getModuleEntries env i) ++ directModels do
      let info ← getConstInfo decl
      let scope := info.type.isAppOf ``ScopeBinding
      let direct := info.type.isAppOf ``LegalModel
      let provisionProjection := if direct then ``LegalModel.provision else if scope then ``ScopeBinding.provision else ``ValueBinding.provision
      let quotationProjection := if direct then ``LegalModel.quotation else if scope then ``ScopeBinding.quotation else ``ValueBinding.quotation
      let p ← Meta.evalExpr Provision (mkConst ``Provision) (← Meta.mkAppM provisionProjection #[mkConst decl])
      let q ← Meta.evalExpr String (mkConst ``String) (← Meta.mkAppM quotationProjection #[mkConst decl])
      let supportingProjection := if direct then ``LegalModel.supporting else if scope then ``ScopeBinding.supporting else ``ValueBinding.supporting
      let supporting ← Meta.evalExpr (List SourceText) (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
          (← Meta.mkAppM supportingProjection #[mkConst decl])
      let statusProjection := if direct then ``LegalModel.readingStatus else if scope then ``ScopeBinding.readingStatus else ``ValueBinding.readingStatus
      let status ← Meta.evalExpr (Option Bool) (mkApp (mkConst ``Option [0]) (mkConst ``Bool))
          (← Meta.mkAppM statusProjection #[mkConst decl])
      let readingState := match status with
        | none => "missing"
        | some false => "incomplete"
        | some true => "declared"
      let supportingJson := supporting.map fun source =>
        let p := source.provision
        Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
          ("edition", toJson p.edition), ("article", toJson p.article.base), ("suffix", toJson p.article.suffix),
          ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      let modelRefs := (info.value?.map (·.getUsedConstants) |>.getD #[]).filter (modelTag.hasTag env)
      let row := Json.mkObj (identityFields p.law ++ [("directModel", toJson direct), ("reading", toJson readingState), ("models", toJson (modelRefs.map Name.toString)), ("supporting", toJson supportingJson), ("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson (if scope then "scope" else "value")),
        ("edition", toJson p.edition), ("article", toJson p.article.base),
        ("suffix", toJson p.article.suffix), ("paragraph", toJson p.paragraph), ("quotation", toJson q)])
      IO.println row.compress

#eval discoverNormVerify
