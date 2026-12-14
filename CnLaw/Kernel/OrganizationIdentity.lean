import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel

/-!
# 组织身份与原文名称

机关的稳定身份、原文表述及具体授权是不同对象。内核不登记任何机关名称；
专题在有版别的解释绑定旁声明名称映射。名称匹配不产生职权。
-/

namespace CnLaw.Organization

/-- 一项身份的法定名称及经解释确认的别称。允许多个名称指向同一身份，
不把别称当作独立机关。每个名称须在这次绑定的同版原文中有依据。 -/
structure IdentityNames {α : Type} (model : CnLaw.LegalModel α) where
  names : List String
  nonempty : !names.isEmpty = true
  distinct : names.Nodup
  termsPresent : names.all (fun name => !(name == "")) = true
  /-- 主法源明示该机关为规范主体，而不只是被列举或设立的对象。
  这一语义标记可驱动主体名称对照，不自动声明整个规范已一致。 -/
  sourceSubject : Bool := false

/-- 原文可核验性与名称解码分开，核验层对真实固定原文另行确认。 -/
def IdentityNames.sourceTermsPresent {α : Type} {model : CnLaw.LegalModel α}
    (mapping : IdentityNames model) : Bool :=
  mapping.names.all (fun name =>
    !(name == "") &&
      (model.quotation.contains name || model.supporting.any (fun source =>
        source.provision.law == model.provision.law &&
        source.provision.edition == model.provision.edition &&
        source.quotation.contains name)))

/-- 仅做显式名称解码；没有映射的名称保持未知，不猜测同名机构的权限。 -/
def IdentityNames.decode {α : Type} {model : CnLaw.LegalModel α}
    (mapping : IdentityNames model) (name : String) : Option α :=
  if mapping.names.contains name then some model.expected else none

end CnLaw.Organization
