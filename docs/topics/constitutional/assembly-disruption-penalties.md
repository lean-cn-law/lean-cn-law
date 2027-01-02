# 扰乱、冲击或者破坏依法举行的活动的处罚：集会游行示威法第30条

[English](../../en/topics/constitutional/assembly-disruption-penalties.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/DisruptionPenalties.lean) · [映射分片](../../mapping/constitutional/assembly-disruption-penalties.md)

《集会游行示威法》第30条规定扰乱、冲击或者以其他方法破坏依法举行的集会、游行、示威的，公安机关可以处警告或者十五日以下拘留；情节严重构成犯罪的，依法追究刑事责任。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 分句建模，共用第30条完整引文。
- 未纳入：依法举行、扰乱冲击破坏、情节严重构成犯罪与追究刑事责任的具体认定；“十五日以下”以精确整数天数表达；“可以处以”为裁量性规范。

## 模型核到的边界

- **行政责任**：依法举行 ∧ 扰乱、冲击或者以其他方法破坏 ∧ 拘留 ≤ 15 日 ∧ 处警告或者拘留。
- **刑事责任**：依法举行 ∧ 扰乱、冲击或者以其他方法破坏 ∧ 情节严重构成犯罪 ∧ 依法追究刑事责任。

## 算例与边界

- 拘留第15日成立、第16日否定；刑事责任四要件全部成立时成立；任一否定时否定。

## 待法学复核的问题

1. **“扰乱、冲击或者以其他方法破坏”**：行为类型界定。
2. **“情节严重，构成犯罪”**：与刑法罪名的衔接。
3. **行政拘留与刑事责任的关系**：竞合处理。

## 范围与验证

- 模型证明的是第30条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.DisruptionPenalties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/DisruptionPenalties.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
