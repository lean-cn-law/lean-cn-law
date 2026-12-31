import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第十七条：向外国国家送达传票或其他诉讼文书的方式

现行《中华人民共和国外国国家豁免法》（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）第十七条：

中华人民共和国的法院向外国国家送达传票或者其他诉讼文书，应当按照下列方式进行：
（一）该外国国家与中华人民共和国缔结或者共同参加的国际条约规定的方式；
（二）该外国国家接受且中华人民共和国法律不禁止的其他方式。

本模块核验第17条：依两国缔结或共同参加的国际条约规定方式 ∨ 该外国国家接受且中国法律不禁止的其他方式 → 第17条送达方式要求成立。
各方式的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods

open CnLaw CnLaw.Organization

@[legal_model] structure ServiceOfProcessMethodsFacts where
  /-- 该外国国家与中国缔结或共同参加的国际条约规定的方式（第（一）项）。 -/
  methodPerInternationalTreaty : FactStatus
  /-- 该外国国家接受且中国法律不禁止的其他方式（第（二）项）。 -/
  otherMethodAcceptedAndNotProhibited : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17ServiceOfProcessMethods :
    LegalModel (ServiceOfProcessMethodsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2023-09-01"⟩ 17 "1"
       "中华人民共和国的法院向外国国家送达传票或者其他诉讼文书，应当按照下列方式进行：\n（一）该外国国家与中华人民共和国缔结或者共同参加的国际条约规定的方式；\n（二）该外国国家接受且中华人民共和国法律不禁止的其他方式。"
     methods := [.literal]
     conclusion := "依国际条约规定方式 ∨ 外国国家接受且中国法律不禁止的其他方式的，第17条送达方式要求成立；两项均不成立的，不成立。"
     scopeNote := "只核第17条两项择一；各送达方式的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否该外国国家与中华人民共和国缔结或者共同参加的国际条约规定的方式，是否该外国国家接受且中华人民共和国法律不禁止的其他方式。"] },
   fun f =>
     f.methodPerInternationalTreaty.or
       f.otherMethodAcceptedAndNotProhibited⟩

theorem art17_service_methods_iff (f : ServiceOfProcessMethodsFacts) :
    art17ServiceOfProcessMethods.expected f = .established ↔
      (f.methodPerInternationalTreaty = .established ∨
        f.otherMethodAcceptedAndNotProhibited = .established) := by
  unfold art17ServiceOfProcessMethods
  simp only [FactStatus.or_eq_established_iff]

theorem art17_service_methods_negated_iff (f : ServiceOfProcessMethodsFacts) :
    art17ServiceOfProcessMethods.expected f = .negated ↔
      (f.methodPerInternationalTreaty = .negated ∧
        f.otherMethodAcceptedAndNotProhibited = .negated) := by
  unfold art17ServiceOfProcessMethods
  simp only [FactStatus.or_eq_negated_iff]

theorem art17_service_methods_edges :
    art17ServiceOfProcessMethods.expected ⟨.established, .negated⟩ = .established ∧
    art17ServiceOfProcessMethods.expected ⟨.negated, .established⟩ = .established ∧
    art17ServiceOfProcessMethods.expected ⟨.negated, .negated⟩ = .negated ∧
    art17ServiceOfProcessMethods.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17ServiceOfProcessMethods.reading.source.provision.article.base,
        art17ServiceOfProcessMethods.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(17, "1")] := rfl

end CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods
