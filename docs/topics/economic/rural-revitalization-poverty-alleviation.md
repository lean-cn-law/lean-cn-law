# 脱贫地区帮扶与防止返贫机制：乡村振兴促进法第59条

[English](../../en/topics/economic/rural-revitalization-poverty-alleviation.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/PovertyAlleviation.lean) · [映射分片](../../mapping/economic/rural-revitalization-poverty-alleviation.md)

《乡村振兴促进法》第59条分两款规定脱贫地区帮扶长效机制、防止返贫动态监测及对三类特殊地区的支持。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：各项任务履行情况及各类地区、人口范围认定。

## 模型核到的边界

- **第59条第1款**：增强脱贫地区内生发展能力 ∧ 建立低收入人口和欠发达地区帮扶长效机制 ∧ 持续推进脱贫地区发展 ∧ 健全易返贫致贫人口动态监测预警和帮扶机制 ∧ 实现巩固拓展脱贫攻坚成果同乡村振兴有效衔接。
- **第59条第2款**：革命老区支持力度加大 ∧ 民族地区支持力度加大 ∧ 边疆地区支持力度加大。

## 算例与边界

- 第1款五项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款三类地区均加大支持时成立；任一类否定时否定；任一类未定时未定。

## 待法学复核的问题

1. **第1款“有效衔接”**：是否作为独立可判断义务及评价标准。
2. **第2款三类地区**：是否必须同时满足，抑或允许国家差异化支持力度。

## 范围与验证

- 模型证明的是第59条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.PovertyAlleviation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/PovertyAlleviation.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
