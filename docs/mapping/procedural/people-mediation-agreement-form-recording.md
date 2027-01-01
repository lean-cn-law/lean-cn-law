## 《人民调解法》第二十八条：调解协议书与口头协议、记录协议内容

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第二十八条规定经调解达成调解协议可以制作调解协议书；当事人认为无需制作协议书的可以采取口头协议方式；人民调解员应当记录协议内容。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.AgreementFormAndRecording`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.AgreementFormAndRecording`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条第一句（书面协议书） | 经调解达成协议可以制作调解协议书 → 第一句要求成立。 | `art28_written_agreement_iff`, `art28_written_agreement_negated_iff`, `art28_written_agreement_edges` |
| 第28条第二句前段（口头协议） | 当事人认为无需制作协议书时可以采取口头协议方式 → 要求成立。 | `art28_oral_agreement_iff`, `art28_oral_agreement_negated_iff`, `art28_oral_agreement_edges` |
| 第28条第二句后段（记录内容） | 人民调解员记录协议内容 → 要求成立。 | `art28_record_content_iff`, `art28_record_content_negated_iff`, `art28_record_content_edges` |

**未纳入本模块。** 达成协议、无需制作协议书及协议内容记录的具体认定，均由外部事实或有权解释核定；“可以制作”“可以采取”为授权性规范。

**适用说明。** 分句建模，共用第28条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.AgreementFormAndRecording`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/AgreementFormAndRecording.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-agreement-form-recording.json`](../../../data/semantic_coverage/people-mediation-agreement-form-recording.json)。
