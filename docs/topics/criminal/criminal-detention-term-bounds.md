# 拘役的期限：刑法第42条的闭区间核验

[English](../../en/topics/criminal/criminal-detention-term-bounds.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DetentionTermBoundsCrime.lean) · [映射分片](../../mapping/criminal/criminal-detention-term-bounds.md)

《刑法》第42条规定：拘役的期限，为一个月以上六个月以下。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四十二条；辅助法源为第九十九条（以上、以下、以内包括本数）。
- 与既有总则模块不重复。
- 未纳入：具体拘役期限的宣告与折抵计算，拘役的执行方式（第43条）、刑期折抵（第44条）与数罪并罚时的拘役期限（第69条）。

## 模型核到的边界

- **第42条（拘役期限）**：拘役期限月数须在 1 至 6 个月之间（含本数，第99条）。

## 算例与边界

- 月数边界：0 个月否定、1 与 6 个月成立、7 个月否定。

## 待法学复核的问题

1. **拘役期限折抵**：第44条一日折抵一日的衔接（不在本模型）。
2. **数罪并罚**：第69条拘役期限的限制（不在本模型）。

## 范围与验证

- 模型证明的是第42条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DetentionTermBoundsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DetentionTermBoundsCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
