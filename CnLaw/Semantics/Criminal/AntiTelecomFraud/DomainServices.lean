import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二十四条：域名解析、跳转、链接转换服务核验与日志留存追溯

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二十四条：

提供域名解析、域名跳转、网址链接转换服务的，应当按照国家有关规定，核验域名注册、解析信息和互联网协议地址的真实性、准确性，规范域名跳转，记录并留存所提供相应服务的日志信息，支持实现对解析、跳转、转换记录的溯源。

本模块核验第24条：提供域名解析、域名跳转、网址链接转换服务 ∧ 按照国家有关规定核验域名注册、解析信息和互联网协议地址的真实性、准确性 ∧ 规范域名跳转 ∧ 记录并留存所提供相应服务的日志信息 ∧ 支持实现对解析、跳转、转换记录的溯源 → 第24条要求成立。
“域名解析、域名跳转、网址链接转换服务”“国家有关规定”“日志信息”“溯源”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.DomainServices

open CnLaw CnLaw.Organization

@[legal_model] structure DomainServicesFacts where
  /-- 提供域名解析、域名跳转、网址链接转换服务。 -/
  providesDomainResolutionJumpOrConversionServices : FactStatus
  /-- 按照国家有关规定核验域名注册、解析信息和互联网协议地址的真实性、准确性。 -/
  verifiesAuthenticityAndAccuracy : FactStatus
  /-- 规范域名跳转。 -/
  standardizesDomainJump : FactStatus
  /-- 记录并留存所提供相应服务的日志信息。 -/
  recordsAndRetainsLogInfo : FactStatus
  /-- 支持实现对解析、跳转、转换记录的溯源。 -/
  supportsTraceability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24DomainServices :
    LegalModel (DomainServicesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 24 "1"
       "提供域名解析、域名跳转、网址链接转换服务的，应当按照国家有关规定，核验域名注册、解析信息和互联网协议地址的真实性、准确性，规范域名跳转，记录并留存所提供相应服务的日志信息，支持实现对解析、跳转、转换记录的溯源。"
     methods := [.literal]
     conclusion := "提供域名解析、域名跳转、网址链接转换服务 ∧ 按照有关规定核验域名注册解析信息和IP地址真实准确 ∧ 规范域名跳转 ∧ 记录留存日志信息 ∧ 支持溯源记录的，第24条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第24条五要件：“域名解析、域名跳转、网址链接转换服务”“国家有关规定”“日志信息”“溯源”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否提供域名解析、域名跳转、网址链接转换服务，是否按照国家有关规定核验域名注册、解析信息和互联网协议地址的真实性、准确性，是否规范域名跳转，是否记录并留存日志信息，是否支持实现对解析、跳转、转换记录的溯源。"] },
   fun f =>
     ((((f.providesDomainResolutionJumpOrConversionServices.and
         f.verifiesAuthenticityAndAccuracy).and
        f.standardizesDomainJump).and
       f.recordsAndRetainsLogInfo).and f.supportsTraceability)⟩

theorem art24_domain_services_iff (f : DomainServicesFacts) :
    art24DomainServices.expected f = .established ↔
      (f.providesDomainResolutionJumpOrConversionServices = .established ∧
        f.verifiesAuthenticityAndAccuracy = .established ∧
        f.standardizesDomainJump = .established ∧
        f.recordsAndRetainsLogInfo = .established ∧
        f.supportsTraceability = .established) := by
  unfold art24DomainServices
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art24_domain_services_negated_iff (f : DomainServicesFacts) :
    art24DomainServices.expected f = .negated ↔
      (f.providesDomainResolutionJumpOrConversionServices = .negated ∨
        f.verifiesAuthenticityAndAccuracy = .negated ∨
        f.standardizesDomainJump = .negated ∨
        f.recordsAndRetainsLogInfo = .negated ∨
        f.supportsTraceability = .negated) := by
  unfold art24DomainServices
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art24_domain_services_edges :
    art24DomainServices.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art24DomainServices.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art24DomainServices.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art24DomainServices.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art24DomainServices.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art24DomainServices.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art24DomainServices.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24DomainServices.reading.source.provision.article.base,
        art24DomainServices.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(24, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.DomainServices
