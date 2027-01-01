## 《电子签名法》第三十一条：电子认证服务提供者违法行为的责令改正、吊销许可、十年禁业与公告通知

[《中华人民共和国电子签名法》第三十一条](https://www.miit.gov.cn/jgsj/zfs/fl/art/2022/art_e3f623f70c23497e88a941170093446a.html)（`cn_03_019`，2019-04-23 修正）。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability` · 命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 违法行为 | 不遵守规则、信息保存不当或其他违法行为。 | `art31_violation_iff`, `art31_violation_negated_iff`, `art31_violation_edges` |
| 责令改正 | 发生违法行为时核对国务院信息产业主管部门是否责令限期改正。 | `art31_corrective_order_iff`, `art31_corrective_order_negated_iff`, `art31_corrective_order_edges` |
| 吊销许可 | 逾期未改正时核对是否吊销电子认证许可证书。 | `art31_license_revocation_iff`, `art31_license_revocation_negated_iff`, `art31_license_revocation_edges` |
| 禁业期间 | 本条吊证事实确定时，年数恰为十才符合。短于、长于十年均排除。 | `art31_ten_year_ban_iff`, `art31_ten_year_ban_negated_iff`, `art31_ten_year_ban_exact`, `art31_ten_year_ban_edges` |
| 公告和通知 | 吊证后须公告并通知工商行政管理部门。 | `art31_announcement_iff`, `art31_announcement_negated_iff`, `art31_announcement_edges` |

先核对不遵守认证业务规则、未妥善保存认证信息、其他违法行为是否有一项成立。其余模型分别核对责令限期改正、逾期未改正后的吊证、本条的禁业期间以及吊证后的公告和通知。各项事实独立输入，一项措施应当采取并不证明已经采取。

对本条所涉逾期未改正并吊销证书的情形，禁业年数只填写第三十一条对直接负责的主管人员和其他直接责任人员规定的期间。十年才相符。九年缩短了期间，十一年超出了本条规定的期间。模型不计算禁业起止日期，不判断这段时间内是否实际从业，也不合并其他独立依据的限制。

年数核验采用条件式。已排除本条吊证事实，或年数恰好为十时，条件式成立。仅在本条吊证事实成立且年数不等于十时，条件式被否定。不能从条件式成立反推已吊证、禁业已生效或当事人实际守法。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第031条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-service-provider-liability.json`](../../../data/semantic_coverage/electronic-signature-service-provider-liability.json)。
