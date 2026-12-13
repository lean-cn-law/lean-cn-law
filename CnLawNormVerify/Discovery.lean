import CnLawNormVerify.Adapter
import Lean.Attributes

/-! 模型作者声明的核验属性。仅标记已有类型化绑定，不加载抽取数据。 -/
namespace CnLawNormVerify
open Lean

initialize bindingTag : TagAttribute ←
  registerTagAttribute `norm_verify "标记需要 Norm 对照的类型化法律绑定" fun decl => do
    let info ← getConstInfo decl
    unless info.type.isAppOf ``ScopeBinding || info.type.isAppOf ``ValueBinding do
      throwError "@[norm_verify] requires ScopeBinding or ValueBinding: {decl}"

end CnLawNormVerify
