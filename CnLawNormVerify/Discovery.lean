import CnLawNormVerify.Adapter
import Lean.Attributes

/-! 模型作者声明的核验属性。仅标记已有类型化绑定，不加载抽取数据。 -/
namespace CnLawNormVerify
open Lean

/-- 明确声明待形式化的法源；此标记不要求已有 Norm 或已完成模型。 -/
initialize sourceTag : TagAttribute ←
  registerTagAttribute `legal_source "标记原文法源对象" fun decl => do
    let info ← getConstInfo decl
    unless info.type.isConstOf ``SourceText do
      throwError "@[legal_source] requires SourceText: {decl}"

initialize bindingTag : TagAttribute ←
  registerTagAttribute `norm_verify "标记需要 Norm 对照的类型化法律绑定" fun decl => do
    let info ← getConstInfo decl
    unless info.type.isAppOf ``ScopeBinding || info.type.isAppOf ``ValueBinding do
      throwError "@[norm_verify] requires ScopeBinding or ValueBinding: {decl}"

end CnLawNormVerify
