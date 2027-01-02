## 《枪支管理法》第三十九、四十、四十一、四十二、四十五条：刑事责任与治安拘留责任（专题批次）

《中华人民共和国枪支管理法》（cn_04_030，2015-04-24 修正并施行）本批覆盖第 39 条未经许可制造买卖运输枪支及单位犯罪两款、第 40 条指定制造销售企业三类违法行为、第 41 条非法持有私藏及非法运输携带出入境、第 42 条运输枪支安全违规刑事责任与未构成犯罪十五日以下拘留、第 45 条公安机关工作人员四类违法行为刑事与行政责任。

模块 `CnLaw.Semantics.Administrative.FirearmsControl.Liability`，命名空间同。与既有 `FirearmsControl.*` 模块及第一、二批次不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第39条第1款 | 未经许可制造、买卖或者运输枪支 → 依照刑法追究刑事责任；无该行为视为未触发。 | `art39_paragraph1_iff`, `art39_paragraph1_negated_iff`, `art39_paragraph1_edges` |
| 第39条第2款 | 单位有前款行为 → 对单位判处罚金 ∧ 对直接负责主管人员和其他直接责任人员依照刑法追究刑事责任。 | `art39_paragraph2_iff`, `art39_paragraph2_negated_iff`, `art39_paragraph2_edges` |
| 第40条 | 指定制造销售企业实施三类列举行为之一 → 对单位判处罚金 ∧ 对直接负责主管人员和其他直接责任人员依照刑法追究刑事责任；公安机关可以责令停业整顿或吊销许可证件为授权措施。 | `art40_iff`, `art40_negated_iff`, `art40_edges` |
| 第41条 | 非法持有、私藏枪支 ∨ 非法运输、携带枪支入境、出境 → 依照刑法追究刑事责任。 | `art41_iff`, `art41_negated_iff`, `art41_edges` |
| 第42条（刑事） | 违反运输枪支安全规定 ∧ 情节严重 → 依照刑法追究刑事责任。 | `art42_criminal_iff`, `art42_criminal_negated_iff`, `art42_criminal_edges` |
| 第42条（拘留） | 违反运输枪支安全规定 ∧ 未构成犯罪 → 公安机关对直接责任人员处十五日以下拘留；精确 Nat 拘留天数 ≤ 15（边界 14/15/16）。 | `art42_detention_iff`, `art42_detention_negated_iff`, `art42_detention_edges` |
| 第45条（刑事） | 公安机关工作人员实施四类列举行为之一 → 依法追究刑事责任。 | `art45_criminal_iff`, `art45_criminal_negated_iff`, `art45_criminal_edges` |
| 第45条（行政） | 公安机关工作人员实施四类列举行为之一 ∧ 未构成犯罪 → 依法给予行政处分。 | `art45_administrative_iff`, `art45_administrative_negated_iff`, `art45_administrative_edges` |

**未纳入本批。** 第 43、44 条及第 46–50 条留待后续批次；具体犯罪构成、情节严重、单位犯罪及行政处分认定，由外部事实或有权解释核定。第40条“可以责令停业整顿或者吊销许可证件”按授权措施记录，不设强制后果。

**适用说明。** 本批 8 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.FirearmsControl.Liability`；`python scripts/check_semantics_conformance.py --base origin/main`；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/Liability.lean --check-downstream`。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_030/articles/第039、040、041、042、045条.md`；全国覆盖登记见 [`data/semantic_coverage/firearms-liability.json`](../../../data/semantic_coverage/firearms-liability.json)。
