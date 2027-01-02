# 各级人民政府的支持、保障与监督：红十字会法第5条

[English](../../en/topics/social/red-cross-government-support.md) · [Lean 模型](../../../CnLaw/Semantics/Social/RedCrossSociety/GovernmentSupportAndSupervision.lean) · [映射分片](../../mapping/social/red-cross-government-support.md)

《红十字会法》第5条规定各级人民政府对红十字会给予支持和资助，保障红十字会依法履行职责，并对其活动进行监督。

## 法源与范围

- 《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）。
- 与既有 `RedCrossSociety` 模块不重复。
- 未纳入：支持资助、职责保障与活动监督的具体履行及认定。

## 模型核到的边界

- **第5条**：给予支持和资助 ∧ 保障依法履行职责 ∧ 对活动进行监督。

## 算例与边界

- 三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“资助”**：财政预算与补助形式。
2. **“对其活动进行监督”**：监督主体、方式与限度。

## 范围与验证

- 模型证明的是第5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.RedCrossSociety.GovernmentSupportAndSupervision`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/GovernmentSupportAndSupervision.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
