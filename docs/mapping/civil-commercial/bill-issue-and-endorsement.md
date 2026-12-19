## 票据法汇票出票、记载事项与背书转让（第19—28条）

《中华人民共和国票据法》 · cn_03_009 · 2004-08-28 修正施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillIssueAndEndorsement` · 命名空间 `CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillIssueAndEndorsement`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 19 | 汇票定义三项要件合取（出票人签发、委托付款、无条件支付确定金额），negated 主导；汇票分银行汇票与商业汇票（明列分类，未参与布尔证明）。 | `billDefined_established_iff`, `billDefined_negated_dominates` |
| 20 | 出票=签发+交付两要件合取，缺一不成立（fail-closed）。 | `issuanceComplete_established_iff`, `issuanceComplete_fail_closed`, `issuanceComplete_both_undetermined` |
| 21 | 真实委托付款关系+可靠资金来源两项羁束义务合取（缺一违反）；无对价骗取资金为禁止规范（对骗取取反，不编码为授权）。 | `fundingSourceRequired_established_iff`, `fundingSourceRequired_fail_closed`, `noValueFraudProhibited_established_iff`, `noValueFraudProhibited_fraud_negates_compliance` |
| 22 | 七项绝对必要记载事项全部具备方为有效（all 合取，negated 主导），缺一无效（fail-closed）；七项完整列举取自镜像 predicate 逐字子串并作 externalFacts。 | `mandatoryItemsComplete_all_established`, `mandatoryItemsComplete_one_missing_negated`, `mandatoryItemsComplete_one_undetermined`, `billInvalidIfItemMissing_established_iff`, `billInvalidIfItemMissing_all_present_not_invalid` |
| 23 | 付款日期、付款地、出票地记载须清楚明确（三项合取羁束义务）；三项法定推定（未记载付款日期→见票即付等）按『已核定未记载』触发，事实未定保持未定，不误触发、不编码为禁止。 | `optionalItemClarityRequired_established_iff`, `optionalItemClarityRequired_fail_closed`, `paymentDateDefault_trigger_on_confirmed_absence`, `paymentDateDefault_not_trigger_on_recorded`, `paymentDateDefault_undetermined_stays` |
| 24 | 可记载其他出票事项（授权）但不具汇票效力（效力否定）；『本法规定事项以外』开放列举，不臆断范围、不编码为禁止记载。 | `otherItemNoEffect_recorded_no_effect`, `otherItemNoEffect_not_recorded_no_effect_status`, `otherItemNoEffect_undetermined_stays` |
| 25 | 付款日期四种法定形式择一（见票即付/定日付款/出票后定期付款/见票后定期付款，or 主导 established 主导），不臆断第五种；付款日期即到期日（恒等）。 | `paymentDateFormValid_any_established`, `paymentDateFormValid_all_negated`, `paymentDateFormValid_all_undetermined`, `dueDateIsPaymentDate_identity` |
| 26 | 出票人签发后承担保证承兑付款责任（签发为必要条件，fail-closed）；清偿责任以『得不到承兑或者付款』择一触发（or 主导）。 | `drawerGuaranteeDuty_identity`, `drawerGuaranteeDuty_not_issued_no_duty`, `drawerLiquidationTrigger_established_iff`, `drawerLiquidationTrigger_both_negated`, `drawerLiquidationTrigger_one_undetermined_one_established` |
| 27 | 出票人记载『不得转让』为禁止规范（对转让取反，与持票人转让授权主体相对性分列）；转让须背书并交付合取（fail-closed）；背书=背面或粘单记载事项并签章。 | `transferRestrictedByDrawer_recorded_bars_transfer`, `transferRestrictedByDrawer_established_iff`, `transferRequiresEndorseAndDeliver_established_iff`, `transferRequiresEndorseAndDeliver_fail_closed` |
| 28 | 加附粘单为授权（票据凭证不足时『可以』加附）；粘单第一记载人须在粘接处签章（合取羁束义务，fail-closed）。 | `slipFirstSignerDuty_established_iff`, `slipFirstSignerDuty_fail_closed` |

所引原文逐字核对仓库固定镜像 CnLawNational.N.CivilCommercial.S009（现行版施行日 2004-08-28，Layer-1 骨架 110 条/192 款 + Layer-2 霍菲尔德规范层 218 条规范），全法 110 条。中国人大网与 gov.cn 在线精确条文页本轮检索未直击票据法第19—28条（gov.cn 旧公报链接跳首页），回退固定镜像逐字语料为基准并披露。1995-05-10 通过、2004-08-28 修正，本区间第19—28条自制定以来未被修正改动，条号无位移。镜像引文截断披露：第22条第一款 quotation 止于引导句「汇票必须记载下列事项：」，七项完整列举取自同 Item 的 predicate 字段（镜像内逐字子串「表明『汇票』的字样；无条件支付的委托；确定的金额；付款人名称；收款人名称；出票日期；出票人签章」），作 externalFacts/supporting，不虚构引文字句；第25条四种付款日期形式同理取自 predicate 逐字子串。事实未定时按强克莱尼三值语义传播，范围外返回未定而非义务否定；羁束义务（应当/必须/不得）与裁量授权（可以）分列，必要条件一律 fail-closed；未记载状态的法定推定（第23条）与禁止规范严格区分。待外部核定：签发与交付、记载事项状态、资金来源、是否骗取、承兑付款结果、是否记载『不得转让』、背书与交付、粘接处签章。法大大睿契 MCP 本轮实测工具未检出（连续不可用），已改用官方口径镜像逐字语料。
