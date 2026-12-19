## 进出境动植物检疫法进境检疫的准入、报检与放行（第10、11、12、14、15条）

《中华人民共和国进出境动植物检疫法》 · cn_05_011 · 1991-10-30 通过（主席令第五十三号） · 2009-08-27 修正（主席令第十八号） · 1992-04-01 施行 · 全法 8 章 50 条 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.AnimalPlantQuarantine.EntryInspection` · 命名空间 `CnLaw.Semantics.Economic.AnimalPlantQuarantine.EntryInspection`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 10 | 输入动物、动物产品、植物种子、种苗及其他繁殖材料的，检疫审批是进境准入的必要条件：已办理时准入随审批确定（未办理时 fail-closed 不予准入，未定时准入未定）。范围外返回未定，不编码为禁止进境。第28条携带邮寄繁殖材料审批另核。 | `quarantineApproval_necessary`, `quarantineApproval_outside_scope_undetermined` |
| 11 | 通过本条所列方式输入的，两项义务并列：合同或者协议应订明中国法定检疫要求、应订明必须附输出方政府检疫机关出具的检疫证书；两项各自独立成立，缺一即不完全合规；非所列方式时两项均返回未定。 | `contractQuarantine_terms_independent`, `contractQuarantine_outside_scope_undetermined` |
| 12 | 货主或者其代理人应在进境前「或者」进境时报检并持检疫证书、贸易合同等单证；两个时点并列可选、无先后顺位，任一成立且持单证时合规成立；两时点均否定时合规否定，时点或单证未定时未定。 | `entryDeclaration_established_iff`, `entryDeclaration_fail_closed` |
| 14(1) | 输入检疫物未经口岸检疫机关同意不得卸离运输工具，「不得」为禁止性羁束规范：未经同意且范围内时禁止成立；已获同意时禁止不成立；同意未定时禁止未定，不推定可卸离。 | `unloadingRestriction_no_consent_forbidden`, `unloadingRestriction_outside_scope_undetermined` |
| 14(2) | 输入动物需隔离检疫的，应在口岸检疫机关指定的隔离场所检疫，指定场所为必要条件；隔离需求不成立时本款不适用返回未定，不表示免除检疫。第14条第3款其他指定场所条件另核。 | `isolationPlace_necessary`, `isolationPlace_no_need_undetermined` |
| 15(1) | 检疫合格是准予进境的必要条件：合格时准予进境成立、不合格时不成立、未定时进境资格未定（不编码为禁止进境）。海关验放与检疫准入分列：海关凭检疫单证或者报关单印章验放，二者择一，验放状态随凭证独立确定。第15条第2款调离海关监管区凭《检疫调离通知单》验放作 supporting。 | `quarantineClearance_admission_necessary`, `quarantineClearance_release_independent` |

所引第10、11、12、14、15条原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S011）并与商务部全球法规网现行全文双向核对：1991-10-30 通过、2009-08-27 修正、1992-04-01 施行、8 章 50 条。同一法律第20至22条出境检疫、第46条动物与动物产品术语另有专题，本模型不重复。第16、17条检疫不合格的退回／扑杀／除害处理在镜像中为一款多项的部分截取，本专题不据截断引文建模，列为外部事实并披露。第47条国际条约优先另核。事实未定时按强克莱尼三值语义传播，negated 主导 and、established 主导 or；「必须／应当／不得」羁束义务与「可以」裁量授权分列。待法学复核：检疫审批范围、隔离检疫需求认定、检疫合格认定与证书印章真实性。
