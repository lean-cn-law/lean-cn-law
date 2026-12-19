## 票据法汇票保证（第45—50条）

《中华人民共和国票据法》 · cn_03_009 · 2004-08-28 修正施行 · 核对 2026-12-19

模块 CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillGuarantee · 命名空间 CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillGuarantee

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 45 | 汇票债务可由保证人承担保证责任（『可以』为授权许可，非羁束义务）；保证人须由汇票债务人以外的他人担当，本人为债务人则不得为保证人（资格排除，取反，fail-closed）。 | `guaranteeMayBeAssumed_identity`, `guaranteeMayBeAssumed_is_permission_not_duty`, `guarantorEligibility_established_iff`, `guarantorEligibility_debtor_barred`, `guarantorEligibility_undetermined` |
| 46 | 保证人必须在汇票或粘单上记载五项绝对必要事项（表明『保证』字样、保证人名称和住所、被保证人名称、保证日期、保证人签章）；五项全部具备方为有效（all 合取，negated 主导），缺一即不适用。镜像引文止于引导句，五项列举取自 predicate 逐字子串并作 supporting。 | `mandatoryItemsComplete_all_established`, `mandatoryItemsComplete_one_missing_negated`, `mandatoryItemsComplete_one_undetermined` |
| 47 | 未记载被保证人名称时：已承兑汇票以承兑人为被保证人、未承兑汇票以出票人为被保证人（二择一 or，均在承兑状态已核定时触发；已记载则推定不适用；承兑状态未定保持未定）。未记载保证日期时以出票日期为保证日期（法定推定，确认未记载方触发，未定保持未定）。 | `guaranteedPartyDefault_trigger_when_accepted`, `guaranteedPartyDefault_trigger_when_unaccepted`, `guaranteedPartyDefault_no_trigger_when_recorded`, `guaranteedPartyDefault_undetermined_accepted`, `guaranteeDateDefault_trigger`, `guaranteeDateDefault_no_trigger_recorded`, `guaranteeDateDefault_undetermined` |
| 48 | 保证不得附有条件（禁止规范，以『附条件』成立为触发，established→established，不倒置）；但附有条件不影响对汇票的保证责任（附条件成立仍生保证责任，条件不否定效力）——两规范分列，禁止≠无效，反隐藏冲突。 | `conditionalGuaranteeProhibited_identity`, `conditionalGuaranteeProhibited_condition_triggers`, `conditionalGuaranteeValid_identity`, `conditionalGuaranteeValid_condition_not_negating` |
| 49 | 保证人对合法取得汇票的持票人承担保证责任，以『合法取得』与『被保证债务未因记载事项欠缺而无效』两项合取（fail-closed）；但书『被保证债务因记载事项欠缺而无效』为除外，取反排除保证责任。术语相对性：『合法取得』限定票据法本专题。 | `guaranteeLiability_established_iff`, `guaranteeLiability_fail_closed`, `guaranteeLiability_exception_excludes` |
| 50 | 被保证汇票的保证人与被保证人对持票人承担连带责任（二者责任合取，fail-closed）；持票人请求权以『到期后』且『得不到付款』两要件合取为必要条件（fail-closed）；保证人应当足额付款（羁束义务）。 | `jointLiability_established_iff`, `jointLiability_fail_closed`, `holderClaimRight_established_iff`, `holderClaimRight_fail_closed`, `fullPaymentDuty_identity`, `fullPaymentDuty_established` |

所引原文逐字核对仓库固定镜像 CnLawNational.N.CivilCommercial.S009（现行版施行日 2004-08-28，Layer-1 骨架 110 条 + Layer-2 霍菲尔德规范层），第45—50条为第二章「汇票」第四节「保证」。官方全文经中国人大网、国务院公报（gov.cn 2005 年第 1 号主席令第二十二号）、最高人民法院数字图书馆、国家金融监督管理总局四处逐字双向核对，四条信源与镜像一致。1995-05-10 通过、2004-08-28 修正，第45—50条自制定以来未被该次修正改动，条号无位移。镜像引文截断披露：第46条第一款 quotation 止于引导句「保证人必须在汇票或者粘单上记载下列事项：」，五项完整列举取自同 Item 的 predicate 逐字子串（镜像内逐字，含第（一）至第（五）项），作 supporting，不虚构引文字句。三值语义复用 Organization.FactStatus 强克莱尼：negated 主导 and、established 主导 or、not 保持 undetermined；范围外返回未定，不编码为禁止或义务否定。羁束义务（必须/应当）与裁量授权（可以）分列；禁止规范（第48条不得附条件）以被禁止事实成立为触发、不用 .not 倒置；附条件不影响保证责任与禁止附条件分列，禁止≠无效（反隐藏冲突）。待外部核定：保证人资格、五项记载状态、承兑状态、保证日期记载、是否附条件、持票人是否合法取得、被保证债务是否因记载欠缺而无效、是否到期且得不到付款。法大大睿契 MCP 本轮实测工具未检出（list_installed_plugins 返回 No connectors installed，连续不可用），改用官方四源与镜像逐字语料；未使用任何案号识别工具。
