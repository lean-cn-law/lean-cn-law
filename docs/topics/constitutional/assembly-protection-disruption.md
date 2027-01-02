# 禁止扰乱、冲击和破坏依法举行的活动：集会游行示威法第19条

[English](../../en/topics/constitutional/assembly-protection-disruption.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/ProtectionFromDisruption.lean) · [映射分片](../../mapping/constitutional/assembly-protection-disruption.md)

《集会游行示威法》第19条规定依法举行的集会、游行、示威，任何人不得以暴力、胁迫或者其他非法手段进行扰乱、冲击和破坏。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 与既有 `Assembly` 模块不重复。
- 未纳入：依法举行、非法手段及扰乱冲击破坏的具体认定。

## 模型核到的边界

- **第19条**：依法举行 ∧ 不存在（以暴力、胁迫或者其他非法手段 ∧ 扰乱、冲击和破坏）。

## 算例与边界

- 依法举行成立时：非法手段与扰乱行为同时成立 → 否定；两者至少一项明确否定 → 成立；两者均无否定项且至少一项未定时未定；依法举行否定 → 否定。

## 待法学复核的问题

1. **“其他非法手段”**：兜底范围。
2. **“扰乱、冲击和破坏”**：行为形态与责任衔接。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.ProtectionFromDisruption`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ProtectionFromDisruption.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
