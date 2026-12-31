## 《刑法》第三百六十一条：旅馆业等单位人员组织、强迫、引诱、容留、介绍卖淫

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十一条：旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，利用本单位的条件，组织、强迫、引诱、容留、介绍他人卖淫的，依照本法第三百五十八条、第三百五十九条的规定定罪处罚。前款所列单位的主要负责人，犯前款罪的，从重处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.HotelProstitutionFacilitationCrime` · 命名空间 `CnLaw.Semantics.CriminalHotelProstitutionFacilitation`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第361条第一款（构成要件） | 旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员 ∧ 利用本单位的条件 ∧ 组织、强迫、引诱、容留、介绍他人卖淫 → 依照第358条、第359条的规定定罪处罚。 | `art361_paragraph_one_elements_iff`, `art361_paragraph_one_elements_negated_iff`, `art361_paragraph_one_elements_edges` |
| 第361条第二款（主要负责人从重） | 前款所列单位的主要负责人 ∧ 犯前款罪 → 从重处罚。 | `art361_paragraph_two_aggravation_iff`, `art361_paragraph_two_aggravation_negated_iff`, `art361_paragraph_two_aggravation_edges` |

**未纳入本模块。** “单位的人员”“利用本单位的条件”“组织、强迫、引诱、容留、介绍他人卖淫”“单位的主要负责人”的认定，第358条、第359条的构成要件与量刑，“从重处罚”的具体幅度，均由外部规范或事实核定。

**适用说明。** 第361条第一款构成要件为三要件合取，转致第358条、第359条；第二款从重处罚要件为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HotelProstitutionFacilitationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HotelProstitutionFacilitationCrime.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第361条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-hotel-prostitution-facilitation.json`](../../../data/semantic_coverage/criminal-hotel-prostitution-facilitation.json)。
