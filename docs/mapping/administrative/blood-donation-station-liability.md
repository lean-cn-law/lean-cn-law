## 《献血法》第二十一条：血站提供不符合标准血液的法律责任

[《中华人民共和国献血法》第二十一条](https://qpredcross.shqp.gov.cn/qpredcross/flfg/20230920/1138455.html)（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）。

模块 `CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability` · 命名空间 `CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 责令改正 | 血站违法提供不合格血液且法定部门责令改正。 | `art21_correction_order_iff`, `art21_correction_order_negated_iff`, `art21_correction_order_edges` |
| 限期整顿及行政处分 | 违法提供、情节严重并有传播或传播严重危险、两项措施落实。 | `art21_serious_consequences_iff`, `art21_serious_consequences_negated_iff`, `art21_serious_consequences_edges` |
| 刑事追责条件 | 同一违法提供行为构成犯罪。 | `art21_criminal_duty_iff`, `art21_criminal_duty_negated_iff`, `art21_criminal_duty_edges` |
| 追责履行 | 条件成立且已依法追究。传播事实不改变该项。 | `art21_criminal_liability_iff`, `art21_criminal_liability_negated_iff`, `art21_criminal_liability_edges`, `art21_branch_separation` |

以下各项核对同一供血行为。血站违反献血法，向医疗机构提供不符合国家规定标准的血液，由县级以上人民政府卫生行政部门责令改正。第一项同时核对违法提供和责令改正是否落实。

限期整顿和行政处分还要求情节严重，并且造成经血液途径传播的疾病传播或者有传播严重危险。核对措施时，须同时确认限期整顿和对直接负责的主管人员及其他直接责任人员依法给予行政处分。

刑事分句单独核对。上述违法提供行为构成犯罪的，应依法追究刑事责任。再查是否已依法追究。犯罪成立须就该行为另行核定，不能从整顿条件推知，也不取决于是否已经整顿或处分。本专题不判断具体罪名、主体归责和量刑。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-station-liability.json`](../../../data/semantic_coverage/blood-donation-station-liability.json)。
