## 台湾同胞投资保护法 投资权益保护、经营自主权与争议解决路径（第3、8、9、11、12、13条）

《中华人民共和国台湾同胞投资保护法》 · cn_05_018 · 1994-03-05 通过，2016、2019 两次修正（2019-12-28 第二次修正）· 2020-01-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.CrossStraitInvestment.DisputeResolutionAndRights` · 命名空间 `CnLaw.Semantics.Economic.CrossStraitInvestment.DisputeResolutionAndRights`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 3 | 国家依法保护台湾同胞投资者的投资、投资收益和其他合法权益（国家一侧羁束义务，「其他合法权益」为开放列举）；台湾同胞投资必须遵守国家的法律、法规（投资者一侧羁束义务）。两义务分列，守法状态随外部核定事实，不编码为「禁止投资」；不属本法台湾同胞投资时本条不适用，返回未定。 | `rightsProtection_state_duty`, `rightsProtection_compliance_iff`, `rightsProtection_compliance_negated`, `rightsProtection_outside_scope` |
| 8 | 台湾同胞投资企业依法进行经营管理活动时，其经营管理的自主权不受干涉。「依法进行经营管理活动」是保护前提，前提不成立或未核定时本条不适用、返回未定，不编码为「可以干涉」；非台湾同胞投资企业不适用。 | `managementAutonomy_protected_iff`, `managementAutonomy_nonlawful_undetermined`, `managementAutonomy_outside_scope` |
| 9 | 在台湾同胞投资企业集中的地区，可以依法成立台湾同胞投资企业协会（裁量性授权），其合法权益受法律保护（状态随协会成立并享有合法权益的外部事实）。成立许可与权益保护分列；非集中地区本条不适用、返回未定，不编码为「禁止成立」。 | `associationFormation_permitted_iff`, `associationFormation_rights_iff`, `associationFormation_outside_scope` |
| 11 | 台湾同胞投资者可以委托亲友作为其投资的代理人（裁量性授权）。「亲友」限定代理人范围，非亲友或未核定时本条不适用、返回未定或否定，不编码为「禁止委托」；委托人非台湾同胞投资者时不适用。 | `agentAppointment_permitted_iff`, `agentAppointment_permits_only_relative`, `agentAppointment_outside_scope` |
| 12 | 台湾同胞投资企业依照国务院关于鼓励台湾同胞投资的有关规定，享受优惠待遇。「依照国务院……有关规定」为必要条件，未核定或不成立时返回未定或否定，不推定优惠待遇成立（fail-closed）；优惠种类、标准与程序不在本模型内。 | `preferentialTreatment_entitlement_iff`, `preferentialTreatment_fail_closed`, `preferentialTreatment_outside_scope` |
| 13(1) 主体前提 | 争议须发生于台湾同胞投资者与其他省、自治区和直辖市的公司、企业、其他经济组织或者个人之间，且须「与投资有关」。主体双方为合取必要条件（negated 主导 and），争议关联性单列外部事实；「其他省、自治区和直辖市」不含台湾、港澳与境外，该作用域依第2条第二款另核、不重证。 | `disputeScope_parties_iff`, `disputeScope_investment_related`, `disputeScope_undetermined_party` |
| 13(1) 协商调解 | 当事人可以通过协商或者调解解决，系两条并列的裁量性程序路径，「或者」不设先后顺位、任一条不抵消另一条（established 主导 or）；不以先协商或先调解为其他程序的前提；争议适用性前提不成立时返回未定。 | `consultationMediation_paths_independent`, `consultationMediation_or_iff`, `consultationMediation_outside_scope` |
| 13(2) 仲裁 | 当事人不愿协商、调解的，或者经协商、调解不成的，可以依据合同中的仲裁条款或者事后达成的书面仲裁协议，提交仲裁机构仲裁。前置情景与仲裁合意为合取必要条件；仲裁条款与书面协议为择一析取；要件未核定时 fail-closed 返回未定，不编码为「禁止仲裁」；仲裁协议效力与裁决执行依仲裁法另核。 | `arbitrationPath_established_iff`, `arbitrationPath_clause_or_agreement`, `arbitrationPath_fail_closed`, `arbitrationPath_outside_scope` |
| 13(3) 诉讼及两款并列 | 当事人未在合同中订立仲裁条款，事后又未达成书面仲裁协议的，可以向人民法院提起诉讼。两个否定事实为合取必要条件，未核定时返回未定、不推定可诉；返回否定仅表示本款授权要件不成立，不等于认定法院无管辖权或仲裁协议有效。第二款授权成立不改写第三款要件，两款并列不互相抵消。 | `litigationPath_established_iff`, `litigationPath_clause_blocks_limitation`, `litigationPath_fail_closed`, `litigationPath_outside_scope`, `arbitration_and_litigation_not_offset` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S018，施行日期标注 2020-01-01）与中国人大网现行全文，六处条款逐字一致。版本沿革：1994-03-05 通过；2016-09-03 第一次修正；2019-12-28 第二次修正，2020-01-01 施行，全法 14 条。旧版条号陷阱：2016 年修正版为 16 条，争议解决在第15条、优惠待遇在第13条；本专题一律锁定现行 14 条版（争议解决第13条、优惠待遇第12条）。事实未定时按强克莱尼三值语义传播：negated 主导 and、established 主导 or；适用前提不成立时返回未定、不编码为结论否定或「禁止」；「可以」为裁量性授权或程序权利资格，「必须」「应当」为羁束义务，分列建模；许可、合意与法定依据作必要条件（fail-closed）。术语按本法定作用域使用，不跨法抽象，不特指任何具体仲裁机构或准据法。本专题不重证已登记或在审的第2条第二款、第4条、第5条、第6条、第10条。待法学复核：仲裁条款与书面仲裁协议的效力认定、仲裁机构选定与裁决承认执行、「企业集中的地区」「与投资有关」「依法」等开放概念的具体标准、国务院鼓励台胞投资有关规定的现行范围。
