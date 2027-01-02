# 犯罪未遂：刑法第23条的构成要件

[English](../../en/topics/criminal/criminal-crime-attempt.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/CrimeAttemptCrime.lean) · [映射分片](../../mapping/criminal/criminal-crime-attempt.md)

《刑法》第23条规定：已经着手实行犯罪，由于犯罪分子意志以外的原因而未得逞的，是犯罪未遂。对于未遂犯，可以比照既遂犯从轻或者减轻处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十三条。
- 与既有总则模块不重复。
- 未纳入：“已经着手实行犯罪”“未得逞”“意志以外的原因”的认定，第二款从宽裁量，未遂与预备、中止的界分。

## 模型核到的边界

- **第23条第一款（构成要件）**：已经着手实行犯罪 ∧ 未得逞 ∧ 由于犯罪分子意志以外的原因 → 犯罪未遂成立。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“已经着手实行犯罪”**：实行行为着手的认定标准。
2. **“未得逞”**：结果未发生的认定。
3. **“意志以外的原因”**：范围。
4. **未遂与预备、中止的界分**：与第22、24条的衔接。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CrimeAttemptCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CrimeAttemptCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
