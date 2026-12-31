## 《外国国家豁免法》第二十条：外交代表机构与外国官员特权豁免的保留

《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）第二十条：本法规定不影响外国的外交代表机构、领事机构、特别使团、驻国际组织代表团、派往国际会议的代表团及上述机构的相关人员根据中华人民共和国的法律、中华人民共和国缔结或者参加的国际条约享有的特权与豁免。本法规定不影响外国国家元首、政府首脑、外交部长及其他具有同等身份的官员根据中华人民共和国的法律、中华人民共和国缔结或者参加的国际条约以及国际习惯享有的特权与豁免。

模块 `CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings`，命名空间 `CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings`。与既有 `Immunity` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第20条第1款 | 外国使领团等机构及人员 ∧ 根据中国法律和国际条约享有的特权与豁免不受本法影响 → 第20条第1款要求成立。 | `art20_diplomatic_institutions_savings_iff`, `art20_diplomatic_institutions_savings_negated_iff`, `art20_diplomatic_institutions_savings_edges` |
| 第20条第2款 | 外国国家元首等官员 ∧ 根据中国法律、国际条约及国际习惯享有的特权与豁免不受本法影响 → 第20条第2款要求成立。 | `art20_state_official_savings_iff`, `art20_state_official_savings_negated_iff`, `art20_state_official_savings_edges` |

**未纳入本模块。** 机构与人员范围、特权豁免依据及“不受本法影响”的具体认定，均由外部规范或事实核定。

**适用说明。** 第20条分两款核验，均为两要件合取。两处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_052/articles/第020条.md`；全国覆盖登记见 [`data/semantic_coverage/foreign-state-immunity-diplomatic-savings.json`](../../../data/semantic_coverage/foreign-state-immunity-diplomatic-savings.json)。
