## 《外国国家豁免法》第十七条：向外国国家送达方式

[《中华人民共和国外国国家豁免法》第十七条第一至三款](https://www.fmprc.gov.cn/web./wjb_673085/zfxxgk_674865/zcfg/fl/202309/t20230901_11137076.shtml)（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）。程序参照[最高人民法院法〔2025〕39号第三、四项](https://www.court.gov.cn/zixun/xiangqing/460071.html)。

模块 `CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods` · 命名空间 `CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第一款一般方式 | 条约方式或接受且不禁止的其他方式，排除公告。 | `art17_ordinary_method_iff`, `art17_ordinary_method_negated_iff`, `art17_ordinary_method_edges` |
| 第二款照会条件 | 两种一般方式都无法完成送达。 | `art17_diplomatic_permission_iff`, `art17_diplomatic_permission_negated_iff`, `art17_diplomatic_permission_edges` |
| 第二款照会程序 | 条件具备，逐级报送，最高人民法院通过外交部向该国外交部门发出。 | `art17_diplomatic_service_iff`, `art17_diplomatic_service_negated_iff`, `art17_diplomatic_service_edges` |
| 第二款完成日 | 照会路径核实且发出日已知，返回该日。 | `art17_completion_day_iff`, `art17_completion_day_none_iff`, `art17_completion_day_edges` |
| 第三款译本 | 依相关条约附译本，无相关条约时附该国官方语言译本。 | `art17_translation_iff`, `art17_translation_negated_iff`, `art17_translation_edges` |

本专题只核对第十七条前三款。场景是中国法院向外国国家送达传票或其他诉讼文书。第一款的两种方式没有先后顺序。可依两国缔结或共同参加的国际条约规定的方式送达，也可用该外国国家接受且中国法律不禁止的其他方式。按最高人民法院通知第三项，排除公告送达。

所选一般方式不符合规定，不能证明两种方式都无法完成送达。只有分别确认两种方式均无法完成，才可以通过外交照会送达。一次尝试未成功也不能单独证明这一点。再查文书是否逐级报最高人民法院，以及最高人民法院是否通过外交部向该外国国家外交部门发出照会。

上述照会路径核实后，发出日视为完成送达之日。输入经核实的发出日序号，返回同一天。路径待核、不适用或发出日不明均不返回日期，应对照路径状态辨别原因。此项不计算第十八条的期限，外交部证明文件的采信另依第十九条处理。

两种路径均须核对译本。有相关条约时核对条约要求的语言，没有相关条约时才核对该国官方语言。条约适用情况未明，不能默认转入后一项。各项单独判断，不推论程序瑕疵的全部后果。第四款的答辩通知和第五款的异议限制未登记。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_052/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/foreign-state-immunity-service-methods.json`](../../../data/semantic_coverage/foreign-state-immunity-service-methods.json)。
