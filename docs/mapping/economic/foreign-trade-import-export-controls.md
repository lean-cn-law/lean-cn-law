## 对外贸易法货物与技术进出口管理制度（第2、13、16、17、18、21条）

《中华人民共和国对外贸易法》 · cn_05_020 · 2025-12-27 第二次修订（主席令第六十七号） · 2026-03-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.ForeignTrade.ImportExportControls` · 命名空间 `CnLaw.Semantics.Economic.ForeignTrade.ImportExportControls`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 2(2) | 对外贸易含货物进出口、技术进出口、国际服务贸易三类并列，任一确立即为对外贸易，不因其他类未定而未定；三类均被否定时不属本法对外贸易。 | `tradeScope_established_iff`, `tradeScope_all_negated`, `tradeScope_undetermined` |
| 13 | 国营贸易管理范围内，经营权确立须经授权企业或者落入国家允许的非授权数量例外，二者并列；擅自进出口且经营权被否定时海关不予放行。不在国营贸易范围时本条不适用，返回未定，不编码为禁止。目录与允许数量由主管部门另行发布，为外部事实。 | `stateTrading_operation_iff`, `stateTrading_authorized_or_exception`, `stateTrading_outside_scope_undetermined` |
| 16 | 货物与技术以自由进出口为原则；存在法律、行政法规另有规定时不适用自由进出口，另有规定被否定时自由确立，未定时自由未定。部门规章、地方性法规不构成此处例外依据。 | `freeImportExport_established_iff`, `freeImportExport_boundary` |
| 17(2) | 自动许可目录内货物，报关前提出申请时主管部门应当予以许可（羁束性许可）；海关验放须已提交自动许可证明，许可与验放分列，各自独立确定。不在自动许可目录时返回未定。 | `automaticLicense_granted_iff`, `automaticLicense_license_and_clearance_separated`, `automaticLicense_outside_scope_undetermined` |
| 17(3) | 自由进出口技术，合同备案登记的合规状态随是否已备案确定；非自由进出口技术或者自由状态未定时本款不适用，返回未定。限制进出口技术依第21条许可证管理，不在本模型内。 | `technologyFiling_compliance_iff`, `technologyFiling_nonfree_undetermined` |
| 18 | 基于本条所列原因之一，国家「可以」禁止或者限制有关货物、技术进出口或采取其他必要措施，系裁量性授权资格，不课以强制义务；十二项原因含「其他需要」兜底为开放列举，不编码为封闭枚举；资格状态随是否已认定存在所列原因确定。 | `restrictionAuthorization_qualification`, `restriction_authorization_is_discretionary` |
| 21(1、2) | 配额、许可证管理范围内，进口或者出口须经主管部门许可，许可为必要条件：未许可时不得进出口（fail-closed），许可未定时结果未定；管理义务确立。不在配额、许可证管理范围时本条不适用，返回未定。 | `quotaLicense_permission_iff`, `quotaLicense_license_necessary`, `quotaLicense_outside_scope_undetermined` |
| 21(3) | 国家对部分进出口货物「可以」实行关税配额管理，系裁量授权；「部分货物」为开放范围，资格随是否被纳入关税配额管理确定，不推断国家已经实际实行。 | `tariffQuotaEligibility_status` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S020），并与商务部官网 2025 修订全文双向核对，全法 11 章 83 条。第2条对外贸易定义、第13条国营贸易、第16条自由进出口与例外、第17条自动许可与备案、第18条禁止限制原因、第21条配额许可证与关税配额均独立建模，本专题不与其他条款重复。事实未定时按强克莱尼三值语义传播，未定只在可能影响结果时使结果未定。待法学复核：国营贸易授权企业范围与允许数量的认定、自动许可目录与验放程序、第18条兜底原因的边界、配额许可证的分配与关税配额的具体货物范围。
