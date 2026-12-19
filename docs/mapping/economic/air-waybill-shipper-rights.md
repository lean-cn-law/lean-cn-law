## 民用航空法航空货运单与托运人、收货人权利

《中华人民共和国民用航空法》 · cn_05_024 · 2026-07-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.CivilAviation.WaybillAndShipperRights` · 命名空间 `CnLaw.Semantics.Economic.CivilAviation.WaybillAndShipperRights`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 118.1 | 航空货运单经双方签名并盖章后生效，两要件合取；任一否定即不生效。 | `waybillFormation_established_iff`, `waybillFormation_negated_dominates` |
| 118.2 | 托运人未出示、单证不符合规定或遗失不影响运输合同的存在或有效；单证瑕疵不编码为合同无效，合同效力只由合同成立事实决定（反隐藏冲突，两层判断分列）。 | `contractValidity_defect_does_not_negate`, `contractValidity_independent_of_defect` |
| 119 | 托运人应填写货运单；承运人应请求填写且无相反证据时视为代托运人填写（fail-closed 举证责任）：无请求即不适用推定，相反证据未核定时保持未定，不臆断已代填。 | `deemedFilling_established_iff`, `deemedFilling_no_request_blocked`, `deemedFilling_undetermined_contrary` |
| 121 | 说明声明「不符合规定、不正确或不完全」择一成立（or 主导）；按术语相对性区分托运人填写与承运人填写两条独立赔偿路径，各自与对该方造成的损失合取，禁止归并为单一共享责任谓词。 | `inaccurateStatement_established_if_any`, `inaccurateStatement_negated_only_all`, `statement_liability_bidirectional`, `statement_liability_established_iff` |
| 122 | 数量、体积、情况说明只有在经双方当面查对并在货运单注明或书写外表情况时才构成不利于承运人的证据（fail-closed 必要条件）；要件否定或未核定时不推定已查对。 | `adverse_evidence_requires_check` |
| 123 | 托运人在履行运输合同义务条件下「有权」提回、中止、改交或运回货物（裁量授权，非强制）；行使并致损时应偿付费用（羁束义务分列）；收货人权利开始时托运人权利终止，拒收或无法联系时恢复处置权（or 主导恢复情形）。 | `disposition_right_requires_obligations`, `cost_duty_established_iff`, `cost_duty_negated_when_no_loss`, `disposition_available_established_iff`, `disposition_available_terminated` |
| 124 | 收货人交付请求权要求货物到达、缴付款项、履行运输条件三项合取并排除第123条情形（negated 主导）；承运人承认遗失或应到达之日起七日后仍未到达择一即得主张权（or 主导），七日为公历期间、届满日外部核定。 | `delivery_right_established_iff`, `delivery_right_negated_dominates`, `claim_right_established_if_either`, `claim_right_negated_only_both` |
| 126 | 托运人资料文件缺失/不足/不符造成损失、且非因承运人一方过错所致时承担赔偿责任（例外以 not 排除）；除法律、行政法规另有规定外承运人无检查义务（fail-closed，未核定例外时保持未定，不推定有义务）。 | `document_liability_established_iff`, `document_liability_excluded_by_carrier_fault`, `inspection_duty_default_negated` |

所引原文逐字核对中国民用航空局官网现行全文与仓库固定镜像逐条规范层（CnLawNational.N.Economic.S024，施行日 2026-07-01），全法262条。1995-10-30通过，历经六次修正后 2025-12-27 修订、2026-07-01 施行。既有登记第50、128—135、137、138、140、142、143、148条（承运人责任与异议期限）不重证，本专题条款区间与之不重叠。事实未定时按强克莱尼三值语义传播，范围外返回未定而非责任否定；裁量授权（有权/可以）与羁束义务（应当/不得）分列，必要条件一律 fail-closed。待法学复核：签名盖章真伪、相反证据的认定、不实形态的具体判断、当面查对的程序证明、七日届满的日历计算、资料「必需性」与承运人过错的认定、检查义务例外是否有其他法律行政法规规定。
