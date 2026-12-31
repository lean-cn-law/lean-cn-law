import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第十三条：主叫号码传送、线路出租与国际通信出入口规范

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第十三条：

电信业务经营者应当规范真实主叫号码传送和电信线路出租，对改号电话进行封堵拦截和溯源核查。

电信业务经营者应当严格规范国际通信业务出入口局主叫号码传送，真实、准确向用户提示来电号码所属国家或者地区，对网内和网间虚假主叫、不规范主叫进行识别、拦截。

本模块核验第13条的两组要件：
主叫与线路规范：电信业务经营者 ∧ 规范真实主叫号码传送和电信线路出租 ∧ 对改号电话进行封堵拦截和溯源核查 → 第13条第一款要求成立；
国际出入口规范：电信业务经营者 ∧ 严格规范国际通信业务出入口局主叫号码传送 ∧ 真实、准确提示来电号码所属国家或者地区 ∧ 对网内和网间虚假主叫、不规范主叫识别、拦截 → 第13条第二款要求成立。
“真实主叫号码传送”“电信线路出租”“改号电话”“国际通信业务出入口局”“虚假主叫、不规范主叫”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.CallerId

open CnLaw CnLaw.Organization

/-! ## 一、第13条第一款：真实主叫传送与线路出租规范 -/

@[legal_model] structure CallerIdAndLineFacts where
  /-- 电信业务经营者。 -/
  isTelecomBusinessOperator : FactStatus
  /-- 规范真实主叫号码传送和电信线路出租。 -/
  standardizesCallerIdTransmissionAndLineRental : FactStatus
  /-- 对改号电话进行封堵拦截和溯源核查。 -/
  blocksAndTracesModifiedNumberCalls : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13CallerIdAndLineRules :
    LegalModel (CallerIdAndLineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 13 "1"
       "电信业务经营者应当规范真实主叫号码传送和电信线路出租，对改号电话进行封堵拦截和溯源核查。"
     methods := [.literal]
     conclusion := "电信业务经营者 ∧ 规范真实主叫号码传送和电信线路出租 ∧ 对改号电话进行封堵拦截和溯源核查的，第13条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第13条第一款的三要件：“真实主叫号码传送”“电信线路出租”“改号电话”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者，是否规范真实主叫号码传送和电信线路出租，是否对改号电话进行封堵拦截和溯源核查。"] },
   fun f =>
     (f.isTelecomBusinessOperator.and
        f.standardizesCallerIdTransmissionAndLineRental).and
       f.blocksAndTracesModifiedNumberCalls⟩

theorem art13_caller_id_and_line_rules_iff (f : CallerIdAndLineFacts) :
    art13CallerIdAndLineRules.expected f = .established ↔
      (f.isTelecomBusinessOperator = .established ∧
        f.standardizesCallerIdTransmissionAndLineRental = .established ∧
        f.blocksAndTracesModifiedNumberCalls = .established) := by
  unfold art13CallerIdAndLineRules
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art13_caller_id_and_line_rules_negated_iff (f : CallerIdAndLineFacts) :
    art13CallerIdAndLineRules.expected f = .negated ↔
      (f.isTelecomBusinessOperator = .negated ∨
        f.standardizesCallerIdTransmissionAndLineRental = .negated ∨
        f.blocksAndTracesModifiedNumberCalls = .negated) := by
  unfold art13CallerIdAndLineRules
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art13_caller_id_and_line_rules_edges :
    art13CallerIdAndLineRules.expected ⟨.established, .established, .established⟩ = .established ∧
    art13CallerIdAndLineRules.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art13CallerIdAndLineRules.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art13CallerIdAndLineRules.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art13CallerIdAndLineRules.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第13条第二款：国际通信业务出入口局主叫号码规范 -/

@[legal_model] structure InternationalGatewayFacts where
  /-- 电信业务经营者。 -/
  isTelecomBusinessOperator : FactStatus
  /-- 严格规范国际通信业务出入口局主叫号码传送。 -/
  standardizesInternationalGatewayCallerId : FactStatus
  /-- 真实、准确向用户提示来电号码所属国家或者地区。 -/
  promptsCallerCountryOrRegion : FactStatus
  /-- 对网内和网间虚假主叫、不规范主叫进行识别、拦截。 -/
  identifiesAndBlocksAbnormalCallerIds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13InternationalGateway :
    LegalModel (InternationalGatewayFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 13 "2"
       "电信业务经营者应当严格规范国际通信业务出入口局主叫号码传送，真实、准确向用户提示来电号码所属国家或者地区，对网内和网间虚假主叫、不规范主叫进行识别、拦截。"
     methods := [.literal]
     conclusion := "电信业务经营者 ∧ 严格规范国际通信业务出入口局主叫号码传送 ∧ 真实、准确提示来电号码所属国家或者地区 ∧ 对网内和网间虚假主叫、不规范主叫识别、拦截的，第13条第二款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第13条第二款国际出入口规范的四要件：“国际通信业务出入口局”“网内和网间虚假主叫、不规范主叫”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者，是否严格规范国际通信业务出入口局主叫号码传送，是否真实、准确提示来电号码所属国家或者地区，是否对网内和网间虚假主叫、不规范主叫识别、拦截。"] },
   fun f =>
     ((f.isTelecomBusinessOperator.and f.standardizesInternationalGatewayCallerId).and
        f.promptsCallerCountryOrRegion).and f.identifiesAndBlocksAbnormalCallerIds⟩

theorem art13_international_gateway_iff (f : InternationalGatewayFacts) :
    art13InternationalGateway.expected f = .established ↔
      (f.isTelecomBusinessOperator = .established ∧
        f.standardizesInternationalGatewayCallerId = .established ∧
        f.promptsCallerCountryOrRegion = .established ∧
        f.identifiesAndBlocksAbnormalCallerIds = .established) := by
  unfold art13InternationalGateway
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art13_international_gateway_negated_iff (f : InternationalGatewayFacts) :
    art13InternationalGateway.expected f = .negated ↔
      (f.isTelecomBusinessOperator = .negated ∨
        f.standardizesInternationalGatewayCallerId = .negated ∨
        f.promptsCallerCountryOrRegion = .negated ∨
        f.identifiesAndBlocksAbnormalCallerIds = .negated) := by
  unfold art13InternationalGateway
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art13_international_gateway_edges :
    art13InternationalGateway.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art13InternationalGateway.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art13InternationalGateway.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art13InternationalGateway.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art13InternationalGateway.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art13InternationalGateway.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art13CallerIdAndLineRules.reading.source.provision.article.base,
        art13CallerIdAndLineRules.reading.source.provision.paragraph),
      (art13InternationalGateway.reading.source.provision.article.base,
        art13InternationalGateway.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(13, "1"), (13, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.CallerId
