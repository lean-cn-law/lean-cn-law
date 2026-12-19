import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国对外贸易法》第2条、第13条、第16条、
第17条、第18条、第21条 · 货物与技术进出口管理制度

1994-05-12 通过，2004-04-06 第一次修订，2016、2022 两次修正，
2025-12-27 第二次修订（主席令第六十七号），2026-03-01 施行，
全法 11 章 83 条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S020，施行日期标注 2026-03-01）。

本专题只核六处：第2条对外贸易的三类构成；第13条国营贸易
管理下经授权企业经营、国家允许部分数量的例外与海关不予
放行；第16条货物与技术自由进出口及其「法律、行政法规另有
规定」例外；第17条自动许可货物报关前申请应当许可与凭证明
验放、自由进出口技术的合同备案登记；第18条基于所列原因
禁止或者限制进出口的裁量授权；第21条配额、许可证管理下
许可作为进口或者出口的必要条件与关税配额管理。

事实未定时按强克莱尼三值语义传播：未定只在可能影响结果时
使结果未定，已有析取分支确立或者合取项被否定而恒定结果时
不污染结果。条文只对特定主体或者特定对象给出结论的，主体
或者对象类别是明示入参，前提不成立时返回未定（本条不适用），
不编码为结论否定。「可以」「可以实行」是裁量性授权资格，
与羁束性的「应当予以许可」分列，不混同。第18条所列原因
为开放列举，不编码为封闭枚举。
-/

namespace CnLaw.Semantics.Economic.ForeignTrade.ImportExportControls
open CnLaw CnLaw.Organization

/-- 第2条第二款对外贸易的三类构成：货物进出口、技术进出口、
国际服务贸易三者并列，任一确立即为对外贸易；三者均被否定
时不属于本法规定的对外贸易，三类中任一未定且其余未确立时
为未定。与对外贸易有关的知识产权保护由本法其他条款规定，
不在本模型内。 -/
@[legal_model] def tradeScope :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_020", "2026-03-01", 2, "2"⟩,
        "本法所称对外贸易，是指货物进出口、技术进出口和国际服务贸易。"⟩
     methods := [.literal]
     conclusion := "对外贸易包括货物进出口、技术进出口和国际服务贸易三类，任一确立即为本法规定的对外贸易。"
     scopeNote := "只核第2条第二款对外贸易的三类构成；与对外贸易有关的知识产权保护由本法第五条、第五章等规定，不在本模型内；三类之外的活动是否纳入本法须依其他法律判断，本模型返回未定。"
     externalFacts := ["所核活动是否为货物进出口", "所核活动是否为技术进出口", "所核活动是否为国际服务贸易"] },
   fun goodsImportExport technologyImportExport internationalServiceTrade =>
     (goodsImportExport.or technologyImportExport).or internationalServiceTrade⟩

theorem tradeScope_established_iff (a b c : FactStatus) :
    tradeScope.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem tradeScope_all_negated :
    tradeScope.expected .negated .negated .negated = .negated ∧
      tradeScope.expected .established .negated .negated = .established ∧
        tradeScope.expected .negated .undetermined .established = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem tradeScope_undetermined :
    tradeScope.expected .undetermined .negated .negated = .undetermined ∧
      tradeScope.expected .undetermined .negated .established = .established := by
  exact ⟨rfl, rfl⟩

/-- 第13条国营贸易管理：属于国营贸易管理范围的货物，进出口
业务原则上只能由经授权的企业经营；国家允许部分数量由非
授权企业经营的，在该例外范围内不违反第一款。擅自进出口
（既非授权经营又不落入允许的非授权数量例外）的，海关不予
放行。不在国营贸易管理范围时本条不适用，返回未定。货物
目录与授权企业目录由主管部门制定发布，具体允许数量未在
本条规定，均为外部事实。 -/
@[legal_model] structure StateTradingResult where
  operationPermitted : FactStatus
  customsHold : FactStatus

@[legal_model] def stateTrading :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus → StateTradingResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_020", "2026-03-01", 13, "1"⟩,
        "实行国营贸易管理货物的进出口业务只能由经授权的企业经营；但是，国家允许部分数量的国营贸易管理货物的进出口业务由非授权企业经营的除外。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_020", "2026-03-01", 13, "3"⟩,
       "违反本条第一款规定，擅自进出口实行国营贸易管理的货物的，海关不予放行。"⟩,
       .relatedProvision, "违反授权经营要求的，海关不予放行，与第一款经营资格相互印证。"⟩]
     conclusion := "实行国营贸易管理货物的进出口业务原则上只能由经授权企业经营；国家允许部分数量由非授权企业经营的，在该范围内不违反第一款；擅自进出口的海关不予放行。"
     scopeNote := "只核第13条授权经营要求、允许非授权的数量例外与海关不予放行；国营贸易货物目录、授权企业目录由国务院对外贸易主管部门会同有关部门制定调整发布，允许的具体数量条文未规定，不在本模型内。"
     externalFacts := ["所核货物是否属于国营贸易管理范围", "经营者是否为经授权的企业", "所核数量是否属于国家允许非授权企业经营的例外", "是否存在擅自进出口所核货物的情形"] },
   fun inStateTrading authorizedEnterprise allowedNonAuthorizedQuantity unauthorizedImport =>
     match inStateTrading with
     | .established =>
       let permitted := authorizedEnterprise.or allowedNonAuthorizedQuantity
       ⟨permitted, (permitted.not).and unauthorizedImport⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem stateTrading_operation_iff (b c d : FactStatus) :
    (stateTrading.expected .established b c d).operationPermitted =
        .established ↔
      b = .established ∨ c = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem stateTrading_authorized_or_exception :
    (stateTrading.expected .established .established .negated
        .established).operationPermitted = .established ∧
      (stateTrading.expected .established .negated .established
        .established).operationPermitted = .established ∧
      (stateTrading.expected .established .negated .negated
        .established).customsHold = .established ∧
      (stateTrading.expected .established .negated .negated
        .negated).customsHold = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem stateTrading_outside_scope_undetermined :
    (stateTrading.expected .negated .established .negated
        .established).operationPermitted = .undetermined ∧
      (stateTrading.expected .undetermined .negated .negated
        .established).customsHold = .undetermined ∧
      (stateTrading.expected .established .undetermined .negated
        .established).customsHold = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第16条货物与技术自由进出口及其例外：以自由进出口为原则；
存在法律、行政法规另有规定时该准许不适用，另有规定被否定
时自由进出口确立；另有规定未定时为未定。部门规章、规范性
文件不构成此处「法律、行政法规」，是否另有规定为外部事实。 -/
@[legal_model] def freeImportExport :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_020", "2026-03-01", 16, "1"⟩,
        "国家准许货物与技术的自由进出口。但是，法律、行政法规另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "货物与技术以自由进出口为原则；法律、行政法规另有规定时，该自由进出口的准许不适用。"
     scopeNote := "只核第16条自由进出口原则及其「法律、行政法规另有规定」例外；另有规定的具体内容及是否落入限制或禁止目录由第18条、第20条等及其他法律判断，不在本模型内；部门规章、地方性法规不构成此处例外依据。"
     externalFacts := ["是否存在对该货物或者技术另有规定的法律、行政法规"] },
   fun lawOrRegulationException => lawOrRegulationException.not⟩

theorem freeImportExport_established_iff (a : FactStatus) :
    freeImportExport.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem freeImportExport_boundary :
    freeImportExport.expected .negated = .established ∧
      freeImportExport.expected .established = .negated ∧
        freeImportExport.expected .undetermined = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第17条第二款自动许可：对实行自动许可的进出口货物，
收货人、发货人在办理海关报关手续前提出申请的，主管部门
应当予以许可（羁束性许可，非裁量）；海关凭提交的自动许可
证明办理验放手续。许可资格与验放分列：前者取决于报关前
是否申请，后者取决于是否已提交证明。不在自动许可目录时
本条不适用，返回未定。 -/
@[legal_model] structure AutomaticLicenseResult where
  licenseGranted : FactStatus
  customsClearance : FactStatus

@[legal_model] def automaticLicense :
    LegalModel (FactStatus → FactStatus → FactStatus →
      AutomaticLicenseResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_020", "2026-03-01", 17, "2"⟩,
        "实行自动许可的进出口货物，收货人、发货人在办理海关报关手续前提出自动许可申请的，国务院对外贸易主管部门或者其委托的机构应当予以许可；海关凭提交的自动许可证明，办理验放手续。"⟩
     methods := [.literal]
     conclusion := "对实行自动许可的进出口货物，收货人、发货人在报关前提出申请的，主管部门应当予以许可；海关凭提交的自动许可证明验放。"
     scopeNote := "只核第17条第二款报关前申请、应当许可与凭证明验放；实行自动许可的货物目录由主管部门制定发布，申请主体资格、证明形式与验放程序细节不在本模型内；不在目录内的货物本条不适用，返回未定。"
     externalFacts := ["所核货物是否属于自动许可目录", "收货人或者发货人是否在报关前提出自动许可申请", "是否已提交自动许可证明"] },
   fun inAutoLicenseList appliedBeforeCustoms proofSubmitted =>
     match inAutoLicenseList with
     | .established => ⟨appliedBeforeCustoms, proofSubmitted⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem automaticLicense_granted_iff (b c : FactStatus) :
    (automaticLicense.expected .established b c).licenseGranted =
        .established ↔
      b = .established := by
  cases b <;> cases c <;> decide

theorem automaticLicense_license_and_clearance_separated :
    (automaticLicense.expected .established .established
        .negated).licenseGranted = .established ∧
      (automaticLicense.expected .established .established
        .negated).customsClearance = .negated ∧
      (automaticLicense.expected .established .negated
        .established).licenseGranted = .negated ∧
      (automaticLicense.expected .established .negated
        .established).customsClearance = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem automaticLicense_outside_scope_undetermined :
    (automaticLicense.expected .negated .established
        .established).licenseGranted = .undetermined ∧
      (automaticLicense.expected .undetermined .established
        .established).customsClearance = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第17条第三款技术合同备案登记：进出口属于自由进出口的
技术的，应当向主管部门或者其委托机构办理合同备案登记。
本模型表达「属于自由进出口技术且已完成合同备案登记」的
合规状态：自由技术确立时合规状态随是否备案确定；非自由
技术本款不适用，返回未定；自由技术未定时合规状态未定。
限制进出口技术依第21条实行许可证管理，不在本模型内。 -/
@[legal_model] def technologyFiling :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_020", "2026-03-01", 17, "3"⟩,
        "进出口属于自由进出口的技术，应当向国务院对外贸易主管部门或者其委托的机构办理合同备案登记。"⟩
     methods := [.literal]
     conclusion := "进出口属于自由进出口技术的，应当向主管部门或者其委托机构办理合同备案登记。"
     scopeNote := "只核第17条第三款自由进出口技术的合同备案登记合规状态；限制进出口技术依第21条实行许可证管理，不在本模型内；备案登记的具体程序、材料与法律后果条文未规定。"
     externalFacts := ["所核技术是否属于自由进出口技术", "是否已办理合同备案登记"] },
   fun freeTechnology filed =>
     match freeTechnology with
     | .established => filed
     | _ => .undetermined⟩

theorem technologyFiling_compliance_iff :
    technologyFiling.expected .established .established = .established ∧
      technologyFiling.expected .established .negated = .negated ∧
        technologyFiling.expected .established .undetermined = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem technologyFiling_nonfree_undetermined :
    technologyFiling.expected .negated .established = .undetermined ∧
      technologyFiling.expected .undetermined .established = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第18条禁止或者限制进出口的裁量授权：国家基于本条所列
原因之一，可以禁止或者限制有关货物、技术进出口或者采取
其他必要措施。「可以」是裁量性授权资格，不课以必须禁止或
限制的义务；本条所列原因为开放列举（含「其他需要」兜底），
以单一外部事实表示是否已认定存在所列原因，不编码为封闭
枚举。是否实际采取措施属主管部门裁量，不在本模型内。 -/
@[legal_model] def restrictionAuthorization :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_020", "2026-03-01", 18, "1"⟩,
        "国家基于下列原因，可以禁止或者限制有关货物、技术进出口，或者采取其他必要的措施："⟩
     methods := [.literal]
     conclusion := "国家基于本条所列原因之一，可以禁止或者限制有关货物、技术进出口或者采取其他必要措施；系裁量授权而非强制义务。"
     scopeNote := "只核第18条授权性规范的触发资格：认定存在本条所列原因之一时取得禁止或限制的措施资格；十二项原因含「其他需要」兜底为开放列举，不编码为封闭枚举；具体原因认定、目录发布与是否实际采取措施不在本模型内。"
     externalFacts := ["是否已认定存在本条所列原因之一（含兜底原因）", "主管部门是否已决定采取禁止或者限制措施"] },
   fun listedReason => listedReason⟩

theorem restrictionAuthorization_qualification (a : FactStatus) :
    restrictionAuthorization.expected a = a := by
  cases a <;> rfl

theorem restriction_authorization_is_discretionary :
    restrictionAuthorization.expected .established = .established ∧
      restrictionAuthorization.expected .negated = .negated ∧
        restrictionAuthorization.expected .undetermined = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第21条配额、许可证管理：对限制进出口的货物实行配额、
许可证等方式管理，对限制进出口的技术实行许可证管理；
实行配额、许可证管理的货物、技术，须经主管部门许可方可
进口或者出口，许可为必要条件，未许可时不得进出口，许可
未定时结果未定（fail-closed）。不属于配额、许可证管理的
货物、技术本条不适用，返回未定。 -/
@[legal_model] structure QuotaLicenseResult where
  managementRequired : FactStatus
  importExportPermitted : FactStatus

@[legal_model] def quotaLicense :
    LegalModel (FactStatus → FactStatus → QuotaLicenseResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_020", "2026-03-01", 21, "2"⟩,
        "实行配额、许可证管理的货物、技术，应当按照国务院规定经国务院对外贸易主管部门或者经其会同国务院其他有关部门许可，方可进口或者出口。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_020", "2026-03-01", 21, "1"⟩,
       "国家对限制进出口的货物，实行配额、许可证等方式管理；对限制进出口的技术，实行许可证管理。"⟩,
       .relatedProvision, "配额、许可证管理适用于限制进出口的货物与技术，是许可必要条件的适用前提。"⟩]
     conclusion := "实行配额、许可证管理的货物、技术，须依国务院规定经主管部门许可方可进口或者出口；未经许可不得进出口。"
     scopeNote := "只核第21条配额、许可证管理下许可作为进出口的必要条件；配额与许可证的分配由第22条及国务院规定，关税配额管理另见本条第三款，均不在本模型内；不属于配额、许可证管理的货物技术本条不适用，返回未定。"
     externalFacts := ["所核货物或者技术是否实行配额、许可证管理", "是否已依国务院规定取得主管部门许可"] },
   fun underQuotaLicense licensed =>
     match underQuotaLicense with
     | .established => ⟨.established, licensed⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem quotaLicense_permission_iff (b : FactStatus) :
    (quotaLicense.expected .established b).importExportPermitted =
        .established ↔
      b = .established := by
  cases b <;> decide

theorem quotaLicense_license_necessary :
    (quotaLicense.expected .established .negated).importExportPermitted = .negated ∧
      (quotaLicense.expected .established .undetermined).importExportPermitted = .undetermined ∧
        (quotaLicense.expected .established .established).managementRequired = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem quotaLicense_outside_scope_undetermined :
    (quotaLicense.expected .negated .established).importExportPermitted = .undetermined ∧
      (quotaLicense.expected .undetermined .established).managementRequired = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第21条第三款关税配额管理：国家对部分进出口货物「可以」
实行关税配额管理，系裁量性授权资格，被明确纳入关税配额
管理的货物取得该资格；「部分货物」为开放范围，具体货物
与配额数量由国务院规定，均为外部事实。 -/
@[legal_model] def tariffQuotaEligibility :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_020", "2026-03-01", 21, "3"⟩,
        "国家对部分进出口货物可以实行关税配额管理。"⟩
     methods := [.literal]
     conclusion := "国家对部分进出口货物可以实行关税配额管理，系裁量授权；被纳入关税配额管理的货物具有该资格。"
     scopeNote := "只核第21条第三款关税配额管理的裁量资格；「部分货物」为开放范围，具体货物目录、配额数量与税率由国务院规定，不在本模型内；本模型不推断国家已经实际对某货物实行关税配额管理。"
     externalFacts := ["所核货物是否被纳入关税配额管理范围"] },
   fun designated => designated⟩

theorem tariffQuotaEligibility_status (a : FactStatus) :
    tariffQuotaEligibility.expected a = a := by
  cases a <;> rfl

end CnLaw.Semantics.Economic.ForeignTrade.ImportExportControls
