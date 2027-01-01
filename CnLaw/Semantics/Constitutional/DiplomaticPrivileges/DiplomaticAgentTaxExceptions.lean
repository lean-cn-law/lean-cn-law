import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第十六条：外交代表免纳捐税及其例外

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第十六条：

外交代表免纳捐税，但下列各项除外：

（一）通常计入商品价格或者服务价格内的捐税；

（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；

（三）对来源于中国境内的私人收入所征的捐税；

（四）为其提供特定服务所收的费用。

同一笔款项分别核对四种例外。遗产捐税例外中的排除条件只影响第二项。
总判定限直接适用第十六条的外交代表，另核身份、期间和其他规范的限制。
否定结果只排除本条的免税依据，不能直接得出应缴金额或最终纳税义务。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions

open CnLaw CnLaw.Organization

@[legal_model] structure GoodsServicesTaxExceptionFacts where
  /-- 捐税通常计入商品价格。 -/
  inGoodsPrice : FactStatus
  /-- 捐税通常计入服务价格。 -/
  inServicePrice : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16GoodsServicesTaxException :
    LegalModel (GoodsServicesTaxExceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 16 "1"
       "外交代表免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；\n（三）对来源于中国境内的私人收入所征的捐税；\n（四）为其提供特定服务所收的费用。"
     methods := [.literal]
     conclusion := "捐税通常计入商品价格或服务价格，任一成立即适用第一项。"
     scopeNote := "核对通常的价格构成。一次代收不能自行证明通常计入。"
     externalFacts := ["同一笔捐税通常是否包含在商品价格或服务价格内。"] },
   fun f => f.inGoodsPrice.or f.inServicePrice⟩

theorem art16_goods_services_tax_exception_iff (f : GoodsServicesTaxExceptionFacts) :
    art16GoodsServicesTaxException.expected f = .established ↔
      f.inGoodsPrice = .established ∨
      f.inServicePrice = .established := by
  unfold art16GoodsServicesTaxException
  simp only [FactStatus.or_eq_established_iff]

theorem art16_goods_services_tax_exception_negated_iff (f : GoodsServicesTaxExceptionFacts) :
    art16GoodsServicesTaxException.expected f = .negated ↔
      f.inGoodsPrice = .negated ∧
      f.inServicePrice = .negated := by
  unfold art16GoodsServicesTaxException
  simp only [FactStatus.or_eq_negated_iff]

theorem art16_goods_services_tax_exception_edges :
    art16GoodsServicesTaxException.expected ⟨.established, .established⟩ = .established ∧
    art16GoodsServicesTaxException.expected ⟨.established, .negated⟩ = .established ∧
    art16GoodsServicesTaxException.expected ⟨.negated, .established⟩ = .established ∧
    art16GoodsServicesTaxException.expected ⟨.negated, .negated⟩ = .negated ∧
    art16GoodsServicesTaxException.expected ⟨.negated, .undetermined⟩ = .undetermined ∧
    art16GoodsServicesTaxException.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art16GoodsServicesTaxException.expected ⟨.established, .undetermined⟩ = .established ∧
    art16GoodsServicesTaxException.expected ⟨.undetermined, .established⟩ = .established ∧
    art16GoodsServicesTaxException.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by decide

@[legal_model] structure EstateTaxExceptionFacts where
  /-- 该笔捐税有关遗产。 -/
  estateTax : FactStatus
  /-- 相关外交代表亡故。 -/
  agentDied : FactStatus
  /-- 所涉财产属于该外交代表。 -/
  belongsToAgent : FactStatus
  /-- 该财产位于中国境内。 -/
  inChina : FactStatus
  /-- 该财产属于动产。 -/
  movable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16EstateTaxException :
    LegalModel (EstateTaxExceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 16 "1"
       "外交代表免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；\n（三）对来源于中国境内的私人收入所征的捐税；\n（四）为其提供特定服务所收的费用。"
     methods := [.literal]
     conclusion := "有关遗产的捐税原则上除外。外交代表亡故且所涉财产是其在中国境内的动产时，第二项不适用。"
     scopeNote := "只判断第二项。排除第二项仍须分别检查其他例外。"
     externalFacts := ["遗产捐税、外交代表亡故、所涉财产归属、所在地及动产属性。"] },
   fun f => f.estateTax.and ((f.agentDied.and (f.belongsToAgent.and (f.inChina.and f.movable))).not)⟩

theorem art16_estate_tax_exception_iff (f : EstateTaxExceptionFacts) :
    art16EstateTaxException.expected f = .established ↔
      f.estateTax = .established ∧
      (f.agentDied = .negated ∨ (f.belongsToAgent = .negated ∨ (f.inChina = .negated ∨ f.movable = .negated))) := by
  unfold art16EstateTaxException
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art16_estate_tax_exception_negated_iff (f : EstateTaxExceptionFacts) :
    art16EstateTaxException.expected f = .negated ↔
      f.estateTax = .negated ∨
      (f.agentDied = .established ∧ (f.belongsToAgent = .established ∧ (f.inChina = .established ∧ f.movable = .established))) := by
  unfold art16EstateTaxException
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem art16_estate_tax_exception_edges :
    art16EstateTaxException.expected ⟨.established, .established, .established, .established, .established⟩ = .negated ∧
    art16EstateTaxException.expected ⟨.established, .established, .established, .established, .negated⟩ = .established ∧
    art16EstateTaxException.expected ⟨.established, .established, .established, .negated, .established⟩ = .established ∧
    art16EstateTaxException.expected ⟨.established, .established, .negated, .established, .established⟩ = .established ∧
    art16EstateTaxException.expected ⟨.established, .negated, .established, .established, .established⟩ = .established ∧
    art16EstateTaxException.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art16EstateTaxException.expected ⟨.negated, .established, .negated, .established, .established⟩ = .negated ∧
    art16EstateTaxException.expected ⟨.established, .undetermined, .established, .established, .established⟩ = .undetermined ∧
    art16EstateTaxException.expected ⟨.established, .established, .undetermined, .established, .established⟩ = .undetermined ∧
    art16EstateTaxException.expected ⟨.established, .established, .established, .undetermined, .established⟩ = .undetermined ∧
    art16EstateTaxException.expected ⟨.established, .established, .established, .established, .undetermined⟩ = .undetermined ∧
    art16EstateTaxException.expected ⟨.established, .undetermined, .established, .established, .negated⟩ = .established ∧
    art16EstateTaxException.expected ⟨.undetermined, .established, .established, .negated, .established⟩ = .undetermined ∧
    art16EstateTaxException.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .negated ∧
    art16EstateTaxException.expected ⟨.negated, .undetermined, .undetermined, .undetermined, .undetermined⟩ = .negated ∧
    art16EstateTaxException.expected ⟨.established, .undetermined, .undetermined, .undetermined, .undetermined⟩ = .undetermined := by decide

@[legal_model] structure PrivateIncomeTaxExceptionFacts where
  /-- 该捐税针对私人收入征收。 -/
  onPrivateIncome : FactStatus
  /-- 同一收入来源于中国境内。 -/
  chinaSource : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16PrivateIncomeTaxException :
    LegalModel (PrivateIncomeTaxExceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 16 "1"
       "外交代表免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；\n（三）对来源于中国境内的私人收入所征的捐税；\n（四）为其提供特定服务所收的费用。"
     methods := [.literal]
     conclusion := "所征捐税针对私人收入且该收入来源于中国境内时，适用第三项。"
     scopeNote := "收入来源地与收款地点分别认定。"
     externalFacts := ["征税对象是否为私人收入，该收入是否来源于中国境内。"] },
   fun f => f.onPrivateIncome.and f.chinaSource⟩

theorem art16_private_income_tax_exception_iff (f : PrivateIncomeTaxExceptionFacts) :
    art16PrivateIncomeTaxException.expected f = .established ↔
      f.onPrivateIncome = .established ∧
      f.chinaSource = .established := by
  unfold art16PrivateIncomeTaxException
  simp only [FactStatus.and_eq_established_iff]

theorem art16_private_income_tax_exception_negated_iff (f : PrivateIncomeTaxExceptionFacts) :
    art16PrivateIncomeTaxException.expected f = .negated ↔
      f.onPrivateIncome = .negated ∨
      f.chinaSource = .negated := by
  unfold art16PrivateIncomeTaxException
  simp only [FactStatus.and_eq_negated_iff]

theorem art16_private_income_tax_exception_edges :
    art16PrivateIncomeTaxException.expected ⟨.established, .established⟩ = .established ∧
    art16PrivateIncomeTaxException.expected ⟨.established, .negated⟩ = .negated ∧
    art16PrivateIncomeTaxException.expected ⟨.negated, .established⟩ = .negated ∧
    art16PrivateIncomeTaxException.expected ⟨.negated, .negated⟩ = .negated ∧
    art16PrivateIncomeTaxException.expected ⟨.negated, .undetermined⟩ = .negated ∧
    art16PrivateIncomeTaxException.expected ⟨.undetermined, .negated⟩ = .negated ∧
    art16PrivateIncomeTaxException.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art16PrivateIncomeTaxException.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art16PrivateIncomeTaxException.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by decide

@[legal_model] structure SpecificServiceFeeExceptionFacts where
  /-- 该费用是针对特定服务收取的。 -/
  feeForSpecificService : FactStatus
  /-- 同一服务向该外交代表提供。 -/
  providedToAgent : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16SpecificServiceFeeException :
    LegalModel (SpecificServiceFeeExceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 16 "1"
       "外交代表免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；\n（三）对来源于中国境内的私人收入所征的捐税；\n（四）为其提供特定服务所收的费用。"
     methods := [.literal]
     conclusion := "为该外交代表提供特定服务所收的费用适用第四项。"
     scopeNote := "单独检查服务以及受领人。与第一项所指通常计入价格的捐税分别核对。"
     externalFacts := ["收费所针对的特定服务以及该服务的实际受领人。"] },
   fun f => f.feeForSpecificService.and f.providedToAgent⟩

theorem art16_specific_service_fee_exception_iff (f : SpecificServiceFeeExceptionFacts) :
    art16SpecificServiceFeeException.expected f = .established ↔
      f.feeForSpecificService = .established ∧
      f.providedToAgent = .established := by
  unfold art16SpecificServiceFeeException
  simp only [FactStatus.and_eq_established_iff]

theorem art16_specific_service_fee_exception_negated_iff (f : SpecificServiceFeeExceptionFacts) :
    art16SpecificServiceFeeException.expected f = .negated ↔
      f.feeForSpecificService = .negated ∨
      f.providedToAgent = .negated := by
  unfold art16SpecificServiceFeeException
  simp only [FactStatus.and_eq_negated_iff]

theorem art16_specific_service_fee_exception_edges :
    art16SpecificServiceFeeException.expected ⟨.established, .established⟩ = .established ∧
    art16SpecificServiceFeeException.expected ⟨.established, .negated⟩ = .negated ∧
    art16SpecificServiceFeeException.expected ⟨.negated, .established⟩ = .negated ∧
    art16SpecificServiceFeeException.expected ⟨.negated, .negated⟩ = .negated ∧
    art16SpecificServiceFeeException.expected ⟨.negated, .undetermined⟩ = .negated ∧
    art16SpecificServiceFeeException.expected ⟨.undetermined, .negated⟩ = .negated ∧
    art16SpecificServiceFeeException.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art16SpecificServiceFeeException.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art16SpecificServiceFeeException.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by decide

@[legal_model] structure ExemptionPrincipleFacts where
  /-- 以相关时点的外交代表身份为限，另行核实身份、期间及其他规范的适用限制。 -/
  agentInScope : FactStatus
  /-- 待核款项属于本条规定的捐税类别，尚未扣除各项例外。 -/
  dutyOrTax : FactStatus
  price : GoodsServicesTaxExceptionFacts
  estate : EstateTaxExceptionFacts
  income : PrivateIncomeTaxExceptionFacts
  service : SpecificServiceFeeExceptionFacts
  deriving DecidableEq, Repr

@[legal_model] def art16ExemptionPrinciple :
    LegalModel (ExemptionPrincipleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 16 "1"
       "外交代表免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；\n（三）对来源于中国境内的私人收入所征的捐税；\n（四）为其提供特定服务所收的费用。"
     methods := [.literal]
     conclusion := "直接适用本条的外交代表，就属于捐税的项目，在四项例外均排除时免纳。"
     scopeNote := "四项可并存，单项成立即排除本条免税。其他主体的准用、其他条款或条约限制及最终税负另核。"
     externalFacts := ["相关时点的外交代表身份与适用范围、款项类别及四项所涉的各项具体事实。"] },
   fun f =>
     let excluded := (art16GoodsServicesTaxException.expected f.price).or
       ((art16EstateTaxException.expected f.estate).or
         ((art16PrivateIncomeTaxException.expected f.income).or
           (art16SpecificServiceFeeException.expected f.service)))
     f.agentInScope.and (f.dutyOrTax.and excluded.not)⟩

theorem art16_exemption_principle_iff (f : ExemptionPrincipleFacts) :
    art16ExemptionPrinciple.expected f = .established ↔
      f.agentInScope = .established ∧
      (f.dutyOrTax = .established ∧
      (art16GoodsServicesTaxException.expected f.price = .negated ∧
      (art16EstateTaxException.expected f.estate = .negated ∧
      (art16PrivateIncomeTaxException.expected f.income = .negated ∧
       art16SpecificServiceFeeException.expected f.service = .negated)))) := by
  unfold art16ExemptionPrinciple
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art16_exemption_principle_negated_iff (f : ExemptionPrincipleFacts) :
    art16ExemptionPrinciple.expected f = .negated ↔
      f.agentInScope = .negated ∨
      (f.dutyOrTax = .negated ∨
      (art16GoodsServicesTaxException.expected f.price = .established ∨
      (art16EstateTaxException.expected f.estate = .established ∨
      (art16PrivateIncomeTaxException.expected f.income = .established ∨
       art16SpecificServiceFeeException.expected f.service = .established)))) := by
  unfold art16ExemptionPrinciple
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, FactStatus.or_eq_established_iff]

/-- 同一笔遗产捐税，先固定外交代表亡故且财产属于本人，其他例外均不适用。
把境内动产换成不动产，或改动其他单一事实，比较第十六条的免税结论。 -/
theorem art16_exemption_principle_edges :
    let estate : EstateTaxExceptionFacts :=
      ⟨.established, .established, .established, .established, .established⟩
    let a : ExemptionPrincipleFacts := {
      agentInScope := .established
      dutyOrTax := .established
      price := ⟨.negated, .negated⟩
      estate := estate
      income := ⟨.negated, .negated⟩
      service := ⟨.negated, .negated⟩ }
    let pending := { estate with agentDied := .undetermined }
    let exempt := art16ExemptionPrinciple.expected
    exempt a = .established ∧
    exempt { a with estate := { estate with movable := .negated } } = .negated ∧
    exempt { a with estate := { estate with inChina := .negated } } = .negated ∧
    exempt { a with estate := { estate with belongsToAgent := .negated } } = .negated ∧
    exempt { a with estate := { estate with agentDied := .negated } } = .negated ∧
    exempt { a with estate := pending } = .undetermined ∧
    exempt { a with estate := { estate with movable := .undetermined } } = .undetermined ∧
    exempt { a with estate := { pending with movable := .negated } } = .negated ∧
    exempt { a with price := ⟨.negated, .established⟩ } = .negated ∧
    exempt { a with price := ⟨.established, .negated⟩ } = .negated ∧
    exempt { a with price := ⟨.undetermined, .negated⟩ } = .undetermined ∧
    exempt { a with income := ⟨.established, .established⟩ } = .negated ∧
    exempt { a with income := ⟨.established, .undetermined⟩ } = .undetermined ∧
    exempt { a with service := ⟨.established, .established⟩ } = .negated ∧
    exempt { a with service := ⟨.established, .undetermined⟩ } = .undetermined ∧
    exempt { a with agentInScope := .negated } = .negated ∧
    exempt { a with dutyOrTax := .negated } = .negated ∧
    exempt { a with dutyOrTax := .undetermined } = .undetermined ∧
    exempt { a with agentInScope := .undetermined } = .undetermined ∧
    exempt { a with estate := pending, service := ⟨.established, .established⟩ } = .negated := by
  decide

example :
    [art16GoodsServicesTaxException.reading.source,
     art16EstateTaxException.reading.source,
     art16PrivateIncomeTaxException.reading.source,
     art16SpecificServiceFeeException.reading.source,
     art16ExemptionPrinciple.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(16, "1"), (16, "1"), (16, "1"), (16, "1"), (16, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions
