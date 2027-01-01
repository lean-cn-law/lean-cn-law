## 《反家庭暴力法》第三十五至三十八条：未报案处分、国家工作人员责任、参照适用与施行日期（专题批次）

[《中华人民共和国反家庭暴力法》](https://xxgk.jcgov.gov.cn/szfgzbm/jcsgaj/fdzdgknr_31177/fgwj_31187/202203/t20220321_1570738.shtml)（`cn_06_023`）于 2015-12-27 通过，依第38条自 2016-03-01 施行。本批覆盖第 35 条列举机构未依第14条报案造成严重后果的处分、第 36 条国家工作人员处分与刑事责任、第 37 条家庭成员以外共同生活的人之间暴力参照适用、第 38 条施行日期，共 5 个模型。本批与既有模块及在途 PR 合计完成本法 38/38 条开放 PR 覆盖。

模块 `CnLaw.Semantics.Social.DomesticViolence.LiabilityAndSupplementary`，命名空间同。与既有 `DomesticViolence.Liability`（第33、34条）、`DomesticViolence.Handling`、`FamilyViolence.Protection`、`ProtectionOrders.*` 及在途第8–12条 PR 不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第35条 | 列举机构及其工作人员 ∧ 未依第14条向公安机关报案 ∧ 造成严重后果 → 上级主管部门或者本单位对直接负责主管人员和其他直接责任人员依法给予处分。 | `art35_iff`, `art35_negated_iff`, `art35_edges` |
| 第36条（处分） | 负有反家暴职责的国家工作人员 ∧ 玩忽职守、滥用职权、徇私舞弊 → 依法给予处分。 | `art36_discipline_iff`, `art36_discipline_negated_iff`, `art36_discipline_edges` |
| 第36条（刑事） | 负有反家暴职责的国家工作人员 ∧ 玩忽职守、滥用职权、徇私舞弊 ∧ 构成犯罪 → 依法追究刑事责任。 | `art36_criminal_iff`, `art36_criminal_negated_iff`, `art36_criminal_edges` |
| 第37条 | 家庭成员以外共同生活的人 ∧ 实施暴力行为 → 参照本法规定执行。 | `art37_iff`, `art37_negated_iff`, `art37_edges` |
| 第38条 | 自2016-03-01起施行；有效公历日期不早于2016-03-01成立，早于否定，无效日期未决。 | `art38_effective_iff`, `art38_effective_date_boundary` |

**未纳入本批。** 本批后本法全部条文本批次体系已由开放 PR 覆盖；第35条“未依照本法第十四条规定”的具体报案义务及严重后果认定、第36条犯罪构成、第37条共同生活关系范围，留待法学复核与有权解释核定。本批不作为立法缺陷定性。

**适用说明。** 本批 5 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），日期模型另给出无效日期未决刻画。

**验证。** `lake build CnLaw.Semantics.Social.DomesticViolence.LiabilityAndSupplementary`；`python scripts/check_semantics_conformance.py --base origin/main`；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/LiabilityAndSupplementary.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）；`python scripts/check_anti_false_negative.py --files CnLaw/Semantics/Social/DomesticViolence/LiabilityAndSupplementary.lean`（0 blocking）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_023/articles/第035至038条.md`；全国覆盖登记见 [`data/semantic_coverage/domestic-violence-liability-supplementary.json`](../../../data/semantic_coverage/domestic-violence-liability-supplementary.json)。
