import CnLawNormVerify.Discovery
import Lean

/-! 仅供生成器使用：从已编译的模型环境取得标记声明，不分析 Lean 源文件。 -/
open Lean CnLawNormVerify

unsafe def discoverNormVerify : MetaM Unit := do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    for decl in bindingTag.ext.getModuleEntries env i do
      let info ← getConstInfo decl
      let scope := info.type.isAppOf ``ScopeBinding
      let provisionProjection := if scope then ``ScopeBinding.provision else ``ValueBinding.provision
      let quotationProjection := if scope then ``ScopeBinding.quotation else ``ValueBinding.quotation
      let p ← Meta.evalExpr Provision (mkConst ``Provision) (← Meta.mkAppM provisionProjection #[mkConst decl])
      let q ← Meta.evalExpr String (mkConst ``String) (← Meta.mkAppM quotationProjection #[mkConst decl])
      let row := Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson (if scope then "scope" else "value")),
        ("law", toJson p.law), ("edition", toJson p.edition), ("article", toJson p.article.base),
        ("suffix", toJson p.article.suffix), ("paragraph", toJson p.paragraph), ("quotation", toJson q)]
      IO.println row.compress

#eval discoverNormVerify
