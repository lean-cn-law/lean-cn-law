## 《领事特权与豁免条例》第二十一条：共同生活的配偶及未成年子女的特权与豁免

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第二十一条规定与领事官员、领馆行政技术人员、领馆服务人员共同生活的配偶及未成年子女，分别享有对应人员依第7、17、18、19条所享有的特权与豁免，但身为中国公民或者在中国永久居留的外国人除外。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.FamilyMembers`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.FamilyMembers`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第21条（领事官员家属） | 与领事官员共同生活的配偶及未成年子女 ∧ 非除外身份 → 享有对应特权豁免。 | `art21_officer_family_iff`, `art21_officer_family_negated_iff`, `art21_officer_family_edges` |
| 第21条（行政技术人员家属） | 与行政技术人员共同生活的配偶及未成年子女 ∧ 非除外身份 → 享有对应特权豁免。 | `art21_admin_technical_family_iff`, `art21_admin_technical_family_negated_iff`, `art21_admin_technical_family_edges` |
| 第21条（服务人员家属） | 与服务人员共同生活的配偶及未成年子女 ∧ 非除外身份 → 享有对应特权豁免。 | `art21_service_staff_family_iff`, `art21_service_staff_family_negated_iff`, `art21_service_staff_family_edges` |

**未纳入本模块。** 共同生活、未成年、中国公民或永久居留身份及各项特权豁免具体内容的认定，均由外部事实或有权解释核定。

**适用说明。** 按三类人员分模型，共用第21条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.FamilyMembers`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/FamilyMembers.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-family-members.json`](../../../data/semantic_coverage/consular-privileges-family-members.json)。
