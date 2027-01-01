## 《枪支管理法》第十六、十七、十八、二十一、二十二、二十四条：民用枪支制造、配售与使用管理（专题批次）

《中华人民共和国枪支管理法》（cn_04_030，2015-04-24 修正并施行）本批覆盖第 16 条限额管理三款、第 17 条制造配售限额约束、第 18 条技术标准标识与封闭管理两款、第 21 条民用枪支研制定型、第 22 条禁止仿真枪、第 24 条使用人员要求。

模块 `CnLaw.Semantics.Administrative.FirearmsControl.CivilianFirearms`，命名空间同。与既有 `FirearmsControl.*` 模块及第一章批次不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第16条（三款） | 制造配售限额管理 ∧ 制造年度限额提出/确定/序号编制/下达 ∧ 配售年度限额提出/确定/下达 → 各款要求成立。 | `art16_paragraph1_iff`, `art16_paragraph2_iff`, `art16_paragraph3_iff` |
| 第17条 | 不超限额制造 ∧ 全部交指定配售企业 ∧ 不得自行销售 ∧ 配售企业在限额内配售指定企业枪支 → 第17条要求成立。 | `art17_iff`, `art17_negated_iff`, `art17_edges` |
| 第18条（两款） | 严格按技术标准 ∧ 不改性能结构 ∧ 铸印厂名枪种代码统一序号 ∧ 不造无号重号假号；封闭管理 ∧ 安全措施 ∧ 防丢失 → 各款要求成立。 | `art18_paragraph1_iff`, `art18_paragraph2_iff` |
| 第21条 | 国务院有关业务主管部门会同公安部门组织 ∧ 实施民用枪支研制和定型 → 第21条要求成立。 | `art21_iff`, `art21_negated_iff`, `art21_edges` |
| 第22条 | 禁止制造仿真枪 ∧ 禁止销售仿真枪 → 第22条要求成立。 | `art22_iff`, `art22_negated_iff`, `art22_edges` |
| 第24条 | 掌握性能 ∧ 遵守规定 ∧ 合法安全使用 ∧ 公务用枪人员专门培训 → 第24条要求成立。 | `art24_iff`, `art24_negated_iff`, `art24_edges` |

**未纳入本批。** 第 39–42、45–50 条留待后续批次；限额、技术标准、统一序号、封闭式管理及培训等具体认定，由外部事实或有权解释核定。

**适用说明。** 本批 9 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.FirearmsControl.CivilianFirearms`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/CivilianFirearms.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_030/articles/第016、017、018、021、022、024条.md`；全国覆盖登记见 [`data/semantic_coverage/firearms-civilian-manufacture.json`](../../../data/semantic_coverage/firearms-civilian-manufacture.json)。
