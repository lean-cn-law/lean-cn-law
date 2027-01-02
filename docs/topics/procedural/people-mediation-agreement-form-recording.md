# 调解协议书与口头协议、记录协议内容：人民调解法第28条

[English](../../en/topics/procedural/people-mediation-agreement-form-recording.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/AgreementFormAndRecording.lean) · [映射分片](../../mapping/procedural/people-mediation-agreement-form-recording.md)

《人民调解法》第28条规定经调解达成协议可以制作调解协议书；当事人认为无需制作协议书的可以采取口头协议方式；调解员应当记录协议内容。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：达成协议、无需书面协议书及记录内容的具体认定。

## 模型核到的边界

- **第一句**：经调解达成协议可以制作调解协议书。
- **第二句前段**：当事人认为无需制作协议书时可以采取口头协议方式。
- **第二句后段**：调解员记录协议内容。

## 算例与边界

- 各模型为单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“可以制作”**：书面协议与口头协议的选择。
2. **“记录协议内容”**：记录形式与效力。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.AgreementFormAndRecording`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/AgreementFormAndRecording.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
