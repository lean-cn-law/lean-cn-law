## 《专利法》第五十一条：开放许可的实施、年费减免与许可类型限制

[《中华人民共和国专利法》第五十一条](https://www.cnipa.gov.cn/art/2020/11/23/art_97_155167.html)（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation` · 命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第五十一条第一款 | 推导取得效果。仅有意愿不触发。书面通知与按公告付款也齐备时取得。 | `art51_paragraph1_iff`, `art51_paragraph1_negated_iff`, `art51_paragraph1_edges`, `art51_paragraph1_acquisition` |
| 第五十一条第二款 | 检查开放许可实施期间的年费减免。 | `art51_paragraph2_iff`, `art51_paragraph2_negated_iff`, `art51_paragraph2_edges` |
| 第五十一条第三款前段 | 开放许可与使用费协商齐备时，可以给予普通许可。 | `art51_paragraph3_ordinary_iff`, `art51_paragraph3_ordinary_negated_iff`, `art51_paragraph3_ordinary_edges` |
| 第五十一条第三款但书 | 成立表示开放许可中的同一专利被授予独占或排他许可，落入禁止范围。 | `art51_paragraph3_iff`, `art51_paragraph3_negated_iff`, `art51_paragraph3_edges` |

第一款核对同一单位或个人、同一项开放许可专利。模型以实施意愿、书面通知专利权人、按公告的方式和标准支付许可使用费为输入。三项齐备即依本款取得实施许可，无须另填“已取得许可”或“权利人已确认”。有一项确定欠缺，表示这条取得路径未触发。它不判定违法，也不排除其他许可路径。无确定欠缺而有待核事实时，结果待定。

第二款检查年费减免的履行。第三款的两个问题分别是能否依协商途径给予普通许可，以及某项授予行为是否落入禁止范围。协商不要求实际授予，也不解除同一专利上的独占、排他许可限制。事实由外部证据核实，模型不计算减免幅度，不判定合同效力。

[`data/semantic_coverage/patent-open-license-implementation.json`](../../../data/semantic_coverage/patent-open-license-implementation.json)。
