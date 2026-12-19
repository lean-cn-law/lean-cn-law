import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出境动植物检疫法》第10、11、12、14、15条 · 进境检疫的准入、报检与放行

1991-10-30 第七届全国人大常委会第二十二次会议通过（主席令第五十三号）；
2009-08-27 第十一届全国人大常委会第十次会议《关于修改部分法律的决定》修正
（主席令第十八号）；自 1992-04-01 施行，全法 8 章 50 条。原文逐字核对仓库
固定镜像的逐条规范层（CnLawNational.N.Economic.S011）与商务部全球法规网
现行全文。

本专题只核进境检疫的准入与放行链条：第10条检疫审批的事先申请义务；第11条
合同或者协议中订明中国法定检疫要求与附检疫证书两项并列义务；第12条进境前
或者进境时报检并提交单证；第14条在进境口岸检疫、未经同意不得卸离运输工具、
需隔离检疫的在指定场所检疫；第15条经检疫合格为准予进境的必要条件与海关
凭证验放。同一法律的第20至22条出境检疫、第46条动物与动物产品术语另有专题，
本模型不重复。

反隐藏冲突：第10条审批、第11条合同订明与附证书、第12条报检、第14条卸离
限制均按「必须／应当／不得」羁束义务建模，要件未定时 fail-closed，不推定
准入或放行；第15条以检疫合格为「准予进境」必要条件，合格未定时进境资格
未定，不编码为禁止进境；海关验放与检疫放行是各自独立的要件，分列建模。
第16、17条检疫不合格的退回／扑杀／除害处理镜像引文为一款多项的部分截取，
本专题不据截断引文建模，改列为外部事实并披露。第47条国际条约优先另核，
不在本模型内。
-/

namespace CnLaw.Semantics.Economic.AnimalPlantQuarantine.EntryInspection
open CnLaw CnLaw.Organization

/-- 第10条检疫审批：输入动物、动物产品、植物种子、种苗及其他繁殖材料的，
必须事先提出申请并办理检疫审批手续。「必须」为羁束义务，审批是该类货物
进境准入的必要条件；未申请或者未获批准时 fail-closed 不予准入，审批状态
未定时准入未定。本模型只对落入本条所列范围的货物给出结论，范围外返回未定，
不编码为禁止进境。 -/
@[legal_model] def quarantineApproval :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_011", "2009-08-27", 10, "1"⟩,
        "输入动物、动物产品、植物种子、种苗及其他繁殖材料的，必须事先提出申请，办理检疫审批手续。"⟩
     methods := [.literal]
     conclusion := "输入本条所列货物，必须事先提出申请并办理检疫审批手续，审批为进境准入的必要条件。"
     scopeNote := "只核第10条检疫审批的事先申请义务；所核货物是否属于本条列举范围、是否提出申请、是否获批准均为外部事实；范围外返回未定，不编码为禁止进境；第28条携带邮寄繁殖材料的审批另核。"
     externalFacts := ["输入物是否属于动物、动物产品、植物种子、种苗及其他繁殖材料", "是否已事先提出检疫审批申请并获办理"] },
   fun listedGoods approvalDone =>
     match listedGoods with
     | .established => approvalDone
     | _ => .undetermined⟩

theorem quarantineApproval_necessary (a : FactStatus) :
    quarantineApproval.expected .established a = a ∧
      quarantineApproval.expected .established .negated = .negated ∧
        quarantineApproval.expected .established .undetermined = .undetermined := by
  cases a <;> decide

theorem quarantineApproval_outside_scope_undetermined (a : FactStatus) :
    quarantineApproval.expected .negated a = .undetermined ∧
      quarantineApproval.expected .undetermined a = .undetermined := by
  cases a <;> decide

/-- 第11条合同检疫要求与附证书：通过贸易等方式输入动植物、动植物产品和
其他检疫物的，一项「应当」在合同或者协议中订明中国法定的检疫要求，另一项
「应当」订明必须附有输出国家或者地区政府动植物检疫机关出具的检疫证书。
两项义务并列合取，各自独立成立，缺一即不完全合规；未定时对应义务未定。 -/
@[legal_model] structure ContractQuarantineResult where
  requirementStated : FactStatus
  certificateRequired : FactStatus

@[legal_model] def contractQuarantineTerms :
    LegalModel (FactStatus → FactStatus → FactStatus → ContractQuarantineResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_011", "2009-08-27", 11, "1"⟩,
        "通过贸易、科技合作、交换、赠送、援助等方式输入动植物、动植物产品和其他检疫物的，应当在合同或者协议中订明中国法定的检疫要求，并订明必须附有输出国家或者地区政府动植物检疫机关出具的检疫证书。"⟩
     methods := [.literal]
     conclusion := "输入检疫物的，应当在合同或者协议中订明中国法定检疫要求，并订明必须附输出方政府检疫机关出具的检疫证书，两项义务并列。"
     scopeNote := "只核第11条两项合同订明义务是否成立；输入方式、合同文本与证书实际出具情况为外部事实；本模型不判断检疫证书实质效力，也不把两项义务合并为单一结论。"
     externalFacts := ["是否通过本条所列方式输入检疫物", "合同或者协议是否订明中国法定检疫要求", "合同或者协议是否订明必须附输出方政府检疫机关出具的检疫证书"] },
   fun listedChannel statedRequirement requiredCertificate =>
     match listedChannel with
     | .established => ⟨statedRequirement, requiredCertificate⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem contractQuarantine_terms_independent (a b : FactStatus) :
    (contractQuarantineTerms.expected .established a b).requirementStated = a ∧
      (contractQuarantineTerms.expected .established a b).certificateRequired = b := by
  cases a <;> cases b <;> decide

theorem contractQuarantine_outside_scope_undetermined (a b : FactStatus) :
    (contractQuarantineTerms.expected .negated a b).requirementStated = .undetermined ∧
      (contractQuarantineTerms.expected .undetermined a b).certificateRequired = .undetermined := by
  cases a <;> cases b <;> decide

/-- 第12条报检：货主或者其代理人应当在检疫物进境前或者进境时，持输出国家
或者地区的检疫证书、贸易合同等单证，向进境口岸动植物检疫机关报检。「或者」
在时间上是两个可选时点，任一成立即满足时点要求；报检与时点、持单证三者
为合取必要条件。时点或单证未定时报检合规未定，fail-closed 不推定已报检。 -/
@[legal_model] def entryDeclaration :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_011", "2009-08-27", 12, "1"⟩,
        "货主或者其代理人应当在动植物、动植物产品和其他检疫物进境前或者进境时持输出国家或者地区的检疫证书、贸易合同等单证，向进境口岸动植物检疫机关报检。"⟩
     methods := [.literal]
     conclusion := "货主或者其代理人应当在进境前或者进境时，持检疫证书、贸易合同等单证向进境口岸检疫机关报检。"
     scopeNote := "只核第12条报检的时点与持单证要求；两个时点并列可选、无先后顺位，二者均否定时不满足时点要求；单证是否齐备、是否实际提交为外部事实。"
     externalFacts := ["是否在进境前报检", "是否在进境时报检", "是否持检疫证书、贸易合同等单证报检"] },
   fun beforeEntry atEntry documentsHeld =>
     (beforeEntry.or atEntry).and documentsHeld⟩

theorem entryDeclaration_established_iff (a b c : FactStatus) :
    entryDeclaration.expected a b c = .established ↔
      (a = .established ∨ b = .established) ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem entryDeclaration_fail_closed (c : FactStatus) :
    entryDeclaration.expected .negated .negated c = .negated ∧
      entryDeclaration.expected .established .negated .negated = .negated ∧
        entryDeclaration.expected .undetermined .negated .established = .undetermined := by
  cases c <;> decide

/-- 第14条第一款检疫地点与卸离限制：输入检疫物应当在进境口岸实施检疫；
未经口岸检疫机关同意，不得卸离运输工具。「不得」为禁止性羁束规范，模型
输出表示卸离是否被禁止：在范围内且未经同意确立时禁止成立；已获同意时
禁止不成立；同意状态未定时禁止未定（fail-closed，不推定可卸离）。 -/
@[legal_model] def unloadingRestriction :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_011", "2009-08-27", 14, "1"⟩,
        "未经口岸动植物检疫机关同意，不得卸离运输工具。"⟩
     methods := [.literal]
     conclusion := "输入检疫物未经口岸检疫机关同意不得卸离运输工具。"
     scopeNote := "只核第14条第一款卸离限制的禁止结论；镜像第一款引文为原文后句逐字子串，官网同款前句「输入动植物、动植物产品和其他检疫物，应当在进境口岸实施检疫」为外部法源背景，不属本模型引文；是否属于输入检疫物、是否获口岸检疫机关同意为外部事实；未获同意才触发禁止，不把同意未定编码为允许卸离。"
     externalFacts := ["是否属于输入检疫物", "是否已获口岸动植物检疫机关同意卸离"] },
   fun inScope consentGiven =>
     match inScope with
     | .established => consentGiven.not
     | _ => .undetermined⟩

theorem unloadingRestriction_no_consent_forbidden :
    unloadingRestriction.expected .established .negated = .established ∧
      unloadingRestriction.expected .established .established = .negated ∧
        unloadingRestriction.expected .established .undetermined = .undetermined := by
  decide

theorem unloadingRestriction_outside_scope_undetermined (a : FactStatus) :
    unloadingRestriction.expected .negated a = .undetermined ∧
      unloadingRestriction.expected .undetermined a = .undetermined := by
  cases a <;> decide

/-- 第14条第二款隔离检疫场所：输入动物需隔离检疫的，应当在口岸检疫机关
指定的隔离场所检疫。隔离需求成立时，指定场所合规是隔离检疫合规的必要条件；
隔离需求不成立时本款不适用，返回未定，不编码为无需检疫。 -/
@[legal_model] def isolationPlace :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_011", "2009-08-27", 14, "2"⟩,
        "输入动植物，需隔离检疫的，在口岸动植物检疫机关指定的隔离场所检疫。"⟩
     methods := [.literal]
     conclusion := "输入动物需隔离检疫的，应当在口岸检疫机关指定的隔离场所检疫，指定场所为必要条件。"
     scopeNote := "只核第14条第二款隔离检疫场所要求；是否需隔离检疫、是否在指定场所为外部事实；隔离需求不成立时本款不适用返回未定，不表示免除检疫；第14条第三款其他指定场所条件另核。"
     externalFacts := ["输入动物是否需隔离检疫", "是否在口岸检疫机关指定的隔离场所检疫"] },
   fun isolationNeeded atDesignatedPlace =>
     match isolationNeeded with
     | .established => atDesignatedPlace
     | _ => .undetermined⟩

theorem isolationPlace_necessary (a : FactStatus) :
    isolationPlace.expected .established a = a ∧
      isolationPlace.expected .established .negated = .negated ∧
        isolationPlace.expected .established .undetermined = .undetermined := by
  cases a <;> decide

theorem isolationPlace_no_need_undetermined (a : FactStatus) :
    isolationPlace.expected .negated a = .undetermined ∧
      isolationPlace.expected .undetermined a = .undetermined := by
  cases a <;> decide

/-- 第15条第一款准予进境与海关验放：输入检疫物经检疫合格的，准予进境；
海关凭检疫机关签发的检疫单证或者报关单上的印章验放。检疫合格是准予进境
的必要条件，合格未定时进境资格未定（fail-closed，不推定可进境，也不编码
为禁止进境）；验放凭证为另一独立要件，凭单证或盖章二者择一。 -/
@[legal_model] structure EntryClearanceResult where
  admissionGranted : FactStatus
  customsReleased : FactStatus

@[legal_model] def quarantineClearance :
    LegalModel (FactStatus → FactStatus → EntryClearanceResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_011", "2009-08-27", 15, "1"⟩,
        "海关凭口岸动植物检疫机关签发的检疫单证或者在报关单上加盖的印章验放。"⟩
     methods := [.literal]
     conclusion := "检疫合格为准予进境的必要条件；海关凭检疫单证或者报关单印章验放，二者择一。"
     supporting := [
       ⟨⟨⟨.registered "cn_05_011", "2009-08-27", 16, "2"⟩,
         "经除害处理合格的，准予进境。"⟩,
         .relatedProvision, "第15条第一款官网原文前句「经检疫合格的，准予进境」的准予进境语义，由镜像第16条第二款同句提供逐字法源支持。"⟩,
       ⟨⟨⟨.registered "cn_05_011", "2009-08-27", 15, "2"⟩,
         "输入动植物、动植物产品和其他检疫物，需调离海关监管区检疫的，海关凭口岸动植物检疫机关签发的《检疫调离通知单》验放。"⟩,
         .relatedProvision, "调离海关监管区检疫的，以《检疫调离通知单》作为海关验放的另一依据。"⟩]
     scopeNote := "只核第15条检疫合格、准予进境与海关凭证验放；合格认定、单证或印章是否真实为外部事实；进境资格未定不编码为禁止进境；第16、17条检疫不合格处理不在本模型内。"
     externalFacts := ["输入物是否经检疫合格", "海关是否凭检疫单证或者报关单印章验放"] },
   fun qualified certificateOrSeal => ⟨qualified, certificateOrSeal⟩⟩

theorem quarantineClearance_admission_necessary (c : FactStatus) :
    (quarantineClearance.expected .established c).admissionGranted = .established ∧
      (quarantineClearance.expected .negated c).admissionGranted = .negated ∧
        (quarantineClearance.expected .undetermined c).admissionGranted = .undetermined := by
  cases c <;> decide

theorem quarantineClearance_release_independent (c : FactStatus) :
    (quarantineClearance.expected c .established).customsReleased = .established ∧
      (quarantineClearance.expected c .negated).customsReleased = .negated ∧
        (quarantineClearance.expected c .undetermined).customsReleased = .undetermined := by
  cases c <;> decide

end CnLaw.Semantics.Economic.AnimalPlantQuarantine.EntryInspection
