import CnLaw.Kernel.LawSource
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

/-- 实质法律模型的作者声明。纯辅助定义不要求此标记。没有法源绑定的已标记模型由建议性核验报告列出。 -/
initialize modelTag : TagAttribute ←
  registerTagAttribute `legal_model "标记待绑定法源的实质法律模型" fun decl => do
    let info ← getConstInfo decl
    unless (match info with | .defnInfo _ => true | _ => false) do
      throwError "@[legal_model] requires a model definition: {decl}"

initialize bindingTag : TagAttribute ←
  registerTagAttribute `law_binding "标记与法源关联的类型化法律模型" fun decl => do
    let info ← getConstInfo decl
    unless info.type.isAppOf ``ScopeBinding || info.type.isAppOf ``ValueBinding do
      throwError "@[law_binding] requires ScopeBinding or ValueBinding: {decl}"

end CnLaw.LawSource
