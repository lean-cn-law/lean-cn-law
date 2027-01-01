## 《计量法》第二条：适用范围与遵守义务

[《中华人民共和国计量法》第二条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_53e03a5515914e73a65e2f370907271e.html)（`cn_05_005`，2018-10-26 第五次修正）规定了何时必须遵守本法。

模块 `CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`，命名空间 `CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`。与既有 `Metrology` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条（适用范围） | 五项输入包括地域和四类活动。地域在境内且任一类活动成立，就触发遵守本法的义务。 | `art2_application_scope_compliance_iff`, `art2_application_scope_compliance_negated_iff`, `art2_application_scope_compliance_edges` |

四类活动分别为建立计量基准器具、建立计量标准器具、进行计量检定和从事计量器具的制造、修理、销售或使用。最后一类中，任一行为成立就足够，四种行为都被排除才否定这一类。

地域确定在境外，或者四类活动均被排除时，本条不触发义务。既不能确认境内有列举活动、又不能排除义务时，结论待核。判断对象是是否负有义务，实际履行情况另行查明。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_005/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/metrology-scope-compliance.json`](../../../data/semantic_coverage/metrology-scope-compliance.json)。
