# 临时警戒线与未经许可不得逾越：集会游行示威法第22条

[English](../../en/topics/constitutional/assembly-temporary-cordon.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/TemporaryCordon.lean) · [映射分片](../../mapping/constitutional/assembly-temporary-cordon.md)

《集会游行示威法》第22条规定在特定单位所在地举行或者经过时，主管机关可设置临时警戒线，未经人民警察许可不得逾越。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 与既有 `Assembly` 模块不重复。
- 未纳入：特定单位所在地、设置临时警戒线及未经许可逾越的具体认定；“可以设置”为裁量性规范。

## 模型核到的边界

- **第22条**：在特定单位所在地举行或者经过 ∧ 主管机关设置临时警戒线 ∧ 未未经许可逾越。

## 算例与边界

- 在指定单位所在地举行或者经过成立 ∧ 设置临时警戒线成立时：未经许可逾越否定 → 成立；未经许可逾越成立 → 否定；无否定项且部分要件未定时未定；两个共同要件任一否定 → 否定。

## 待法学复核的问题

1. **“附近”**：临时警戒线的范围。
2. **“未经人民警察许可”**：许可形式与例外。

## 范围与验证

- 模型证明的是第22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.TemporaryCordon`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/TemporaryCordon.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
