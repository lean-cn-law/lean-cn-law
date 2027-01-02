## 邮件内件短少，未见签收记录就能按平常邮件免责吗？

模块 `CnLaw.Semantics.Economic.PostalLaw.OrdinaryLoss`，命名空间 `CnLaw.Semantics.Economic.PostalLaw.OrdinaryLoss`。

[《中华人民共和国邮政法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a75c57f63864fc88e8ccfcca0e8c352.html)（2015 年 4 月 24 日第二次修正并施行）第 45、46 条，结合第 84 条的平常邮件定义。第 84 条看投递时是否**要求**签收。邮件丢失后没有签收记录，不能据此填入“不要求签收”。

假定邮政企业办理的邮件属于普遍服务范围，收寄时未出具收据，内件短少已查明，已经排除企业故意致损。下表给出第 46 条能否免责。

| 投递要求 | 企业重大过失致损 | 第 46 条能否免责 |
| --- | --- | --- |
| 不要求签收 | 已排除 | 可以 |
| 待核 | 已排除 | 待核 |
| 要求签收 | 已排除 | 不能援用，未满足平常邮件定义 |
| 不要求签收 | 待核 | 待核 |
| 不要求签收 | 已证实 | 不能援用，落入法定例外 |

[分类模型](../../../CnLaw/Semantics/Economic/PostalLaw/DefinitionsAndSupplementary.lean)只取平常邮件一项。[原有规则](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean)分别判断损失路径和已经进入本条时的免责。本次将两步连接起来。不能援用第 46 条，仍要另查给据邮件等分类、责任依据和赔偿金额。快件和国际业务特别规则另核。

| 法源与核对目标 | 证明 |
| --- | --- |
| 第 45 条第 1、2 款。范围内的邮件、汇款均适用第五章，范围外转有关民事法律的明文只列邮件。汇款不套用邮件损失形态 | `remittance_bounds`, `civil_cannot_use_exemption` |
| 第 45 条第 3 款、第 46 条和第 84 条。丢失、损毁、内件短少任一成立，再查业务范围和两项收寄投递要求。单纯延误不补足损失形态 | `ordinary_bounds`, `ordinary_pending` |
| 第 46 条。故意、重大过失须与损失有因果关系，任一成立即排除免责。其他事实尚待核时，已知的排除事由仍然有效 | `exemption_bounds`, `exemption_pending`, `shortage_controls` |
| 核对[第 45 条](../../../corpus/national/cn_05_006/articles/第045条.md)和[第 46 条](../../../corpus/national/cn_05_006/articles/第046条.md)的四条抽取记录。区分邮件和汇款，检验删除损失形态、改变连接词、换错邮件类型、遗漏例外 | `terms_and_controls` |
| 第 45 条三款、第 46 条及第 84 条第 9 款。分别核对汇款、范围外邮件、损失、免责与分类的法源版本和款次 | `ordinary_loss_sources` |

[逐条核验入口](../../../CnLaw/Generated/Economic/S006/NormVerify.lean)读取邮政法的真实抽取记录，分别核对主体、内容和例外。
