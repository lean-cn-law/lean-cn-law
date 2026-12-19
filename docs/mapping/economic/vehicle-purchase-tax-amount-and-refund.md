## 车辆购置税税率与应纳税额、外汇折合、减免授权、补缴与退税扣减

《中华人民共和国车辆购置税法》 · cn_05_054 · 2018-12-29 通过，2019-07-01 施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.Taxation.VehiclePurchaseTaxAmountAndRefund` · 命名空间 `CnLaw.Semantics.Economic.Taxation.VehiclePurchaseTaxAmountAndRefund`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 4、5 | 税率为百分之十，应纳税额为计税价格乘以税率，即计税价格的十分之一；计税价格为零时税额为零，计税价格越大税额不减；计税价格为负数属非法输入，不产生金额，不编码为零。 | `taxPayable_of_nonneg`, `taxPayable_zero`, `taxPayable_negative_none`, `taxPayable_monotone` |
| 8 | 以外汇结算价款的，按申报纳税之日人民币汇率中间价折合，折合金额为外汇金额乘以中间价，金额越大折合不减；汇率口径不符或未定时本条无结论，不推定金额为零；外汇金额为负或中间价非正时不产生金额。 | `fxConversion_of_established`, `fxConversion_unestablished_parity_none`, `fxConversion_invalid_input_none`, `fxConversion_monotone` |
| 9 第2款 | 根据国民经济和社会发展的需要，国务院可以规定减征或者其他免征情形，报全国人大常委会备案；需要与规定均成立才算已规定，已规定而未备案时存在备案缺口，备案未定时缺口未定，欠缺备案不推定规定无效。 | `councilRelief_prescribed_iff`, `councilRelief_filingGap_iff`, `councilRelief_undetermined_propagates` |
| 14 | 免税、减税车辆因转让、改变用途等原因不再属于免减范围的，须在转移或变更登记前补缴；计税价格以初次申报计税价格为基准，每满一年扣减百分之十，未满一年不扣减，满十年扣减至零，满年数越长补缴计税价格不增；结果字段明示为计税价格而非应补税额，应补税额为其十分之一，已缴抵扣另核；地位未定或被否定时不给出计税价格，满年数超过十年时不给出计税价格。 | `clawback_established_taxablePrice`, `clawback_no_deduction_at_zero_years`, `clawback_full_deduction_at_ten_years`, `clawback_beyond_ten_years_none`, `clawback_unestablished_none`, `clawback_taxablePrice_antitone`, `clawback_tax_is_tenth_of_taxablePrice` |
| 15 | 已征税车辆退回生产企业或者销售企业的，可以申请退税；退税额以已缴税款为基准，自缴纳税款之日至申请退税之日每满一年扣减百分之十，未满一年不扣减，满十年扣减至零，满年数越长退税额不增；地位未定或被否定时不给出退税额，满年数超过十年时不给出退税额。 | `refund_established_refundAmount`, `refund_no_deduction_at_zero_years`, `refund_full_deduction_at_ten_years`, `refund_beyond_ten_years_none`, `refund_unestablished_none`, `refund_refundAmount_antitone` |

所引原文逐字核对仓库固定镜像逐条规范层。第1至3条纳税人、购置定义与一次性征收、第6条计税价格、第7条低价核定、第11至13条申报地点期限与登记前缴纳已有既有模块登记，第9条第1款五类免征车辆不在本专题内，本专题不重证。满一年起算日口径、满十年后扣减是否归零、欠缺备案的效力后果待法学复核，未主张立法缺陷。
