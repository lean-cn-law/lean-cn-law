## 《民法典》第 621 条　未超过二年或质保期，能否认定通知及时？

[买卖合同检验通知模型](../../../CnLaw/Semantics/CivilCommercial/Contracts/SaleInspectionPeriod.lean)修正了缺少证据时的判断。依据[《民法典》第 620–623 条](https://www.court.gov.cn/zixun/xiangqing/233181.html)（2020 年 5 月 28 日通过）和[最高人民法院买卖合同司法解释第 12 条](https://cicc.court.gov.cn/html/1/380/385/12840.html)（2020 年修正），两份文本均自 2021 年 1 月 1 日施行。

早期算例中的第 829、830 日通知，现明确假设买受人在通知当日才发现或应当发现瑕疵，且已认定合理期限为一日。缺少这些事实时，单凭尚未超过外限，无法得出原算例的及时结论。

假设没有适用的约定检验期限，出卖人不知道且不应当知道瑕疵，买受人第 0 日收货，第 100 日通知，尚未超过外部上限。以下天数是假设已经查明的个案事实。

| 发现或应当发现日 | 合理期限 | 模型结果 |
| --- | --- | --- |
| 第 10 日 | 89 日 | 超过合理期限，视为符合约定 |
| 第 10 日 | 90 日 | 恰好在最后一日通知，及时 |
| 第 10 日 | 未知 | 未定 |
| 未知 | 90 日 | 未定 |

- `art621_timely_iff` 和 `art621_missing_reasonable_facts` 分别检验事实齐全和缺证的情形。`art621_reasonable_notice_concrete` 给出对照算例。
- `art621_outer_limit_basis` 区分二年外限与质保期。即使二者都折算成 730 日，适用依据仍有区别。
- `art621_outer_limit_exceeded` 和 `art621_warranty_overrides_two_year_cap` 分开检验超过外限和仍在质保期内的情况。质保期替代二年上限，仍需核对发现后的合理期限。
- `art621_agreed_notice_interval`、`art622_too_short_agreed_period_only_binds_apparent` 和 `art621_seller_bad_faith_always_unrestricted` 检验适用约定、过短约定对隐蔽瑕疵的回退以及出卖人知道或应当知道的例外。

本次只修正模型，保留二年按 730 日的旧近似。合理期限、发现或应当发现日、约定是否过短和知情情况须另行认定。无通知日沿用已确认怠于通知的输入约定，不能把缺少通知记录直接当作未通知。签收推定仅涉及数量与外观检验。
