# 开放许可的实施、年费减免与许可类型限制：专利法第51条

[English](../../en/topics/civil-commercial/patent-open-license-implementation.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseImplementation.lean) · [映射分片](../../mapping/civil-commercial/patent-open-license-implementation.md)

[《中华人民共和国专利法》第五十一条](https://www.cnipa.gov.cn/art/2020/11/23/art_97_155167.html)（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）。

## 规则与范围

第一款核对同一单位或个人、同一项开放许可专利。模型以实施意愿、书面通知专利权人、按公告的方式和标准支付许可使用费为输入。三项齐备即依本款取得实施许可，无须另填“已取得许可”或“权利人已确认”。有一项确定欠缺，表示这条取得路径未触发。它不判定违法，也不排除其他许可路径。无确定欠缺而有待核事实时，结果待定。

第二款检查年费减免的履行。第三款的两个问题分别是能否依协商途径给予普通许可，以及某项授予行为是否落入禁止范围。协商不要求实际授予，也不解除同一专利上的独占、排他许可限制。事实由外部证据核实，模型不计算减免幅度，不判定合同效力。

## 算例与边界

- 企业仅在比较方案，尚未通知、付款，第一款的取得效果未触发。没有实施意愿也不能由此取得许可。
- 企业有实施意愿，已书面通知并依公告付款，即使尚无单独确认，取得效果成立。若仅付款证据未明，结果待定。
- 开放许可实施期间，确定未相应减免年费，第二款核验不通过。处于期间之外时不触发，条件式通过并不证明实际减免。
- 专利权人实行开放许可，已与被许可人协商使用费，可给予普通许可。若就同一专利给予独占许可或排他许可，第三款禁止范围的判断成立。

## 如何核验

`lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`
