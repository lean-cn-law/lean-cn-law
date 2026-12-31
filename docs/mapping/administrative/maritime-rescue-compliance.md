## 《海上交通安全法》第七十七条：服从救助指令与不配合的救助措施

《中华人民共和国海上交通安全法》（cn_04_005，2021-04-29 修订，2021-09-01 施行）第七十七条：遇险船舶、海上设施、航空器或者遇险人员应当服从海上搜救中心和现场指挥的指令，及时接受救助。遇险船舶、海上设施、航空器不配合救助的，现场指挥根据险情危急情况，可以采取相应救助措施。

模块 `CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance`，命名空间 `CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance`。与既有 `MaritimeTraffic` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第77条第1款 | 遇险对象 ∧ 服从海上搜救中心和现场指挥指令 ∧ 及时接受救助 → 第77条第1款要求成立。 | `art77_rescue_compliance_iff`, `art77_rescue_compliance_negated_iff`, `art77_rescue_compliance_edges` |
| 第77条第2款 | 遇险对象不配合救助 ∧ 现场指挥 ∧ 险情危急情况 ∧ 采取相应救助措施 → 第77条第2款要求成立。 | `art77_non_cooperative_rescue_iff`, `art77_non_cooperative_rescue_negated_iff`, `art77_non_cooperative_rescue_edges` |

**未纳入本模块。** 遇险对象、指令服从、及时接受救助、不配合及现场指挥救助措施的具体认定，均由外部规范或事实核定。

**适用说明。** 第77条分两款核验，均为合取要件；“可以采取”的裁量性质入参说明。两处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_005/articles/第077条.md`；全国覆盖登记见 [`data/semantic_coverage/maritime-rescue-compliance.json`](../../../data/semantic_coverage/maritime-rescue-compliance.json)。
