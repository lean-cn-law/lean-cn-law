## 《电子签名法》第十九条：电子认证业务规则的制定、公布、备案与内容

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第十九条规定电子认证服务提供者制定公布符合国家规定的业务规则并备案，以及业务规则应包括责任范围、作业操作规范、信息安全保障措施等事项。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.BusinessRulesAndFiling`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.BusinessRulesAndFiling`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条第1款（规则制定公布备案） | 制定公布符合国家规定规则 ∧ 向国务院信息产业主管部门备案 → 第1款要求成立。 | `art19_rules_filing_iff`, `art19_rules_filing_negated_iff`, `art19_rules_filing_edges` |
| 第19条第2款（规则内容） | 包括责任范围 ∧ 作业操作规范 ∧ 信息安全保障措施 → 第2款要求成立。 | `art19_rules_content_iff`, `art19_rules_content_negated_iff`, `art19_rules_content_edges` |

**未纳入本模块。** 规则制定公布、备案及三项内容的具体认定，均由外部事实或有权解释核定；“等事项”不穷尽。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.BusinessRulesAndFiling`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/BusinessRulesAndFiling.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第019条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-business-rules-filing.json`](../../../data/semantic_coverage/electronic-signature-business-rules-filing.json)。
