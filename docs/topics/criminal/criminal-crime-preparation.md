# 犯罪预备：刑法第22条的构成要件

[English](../../en/topics/criminal/criminal-crime-preparation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/CrimePreparationCrime.lean) · [映射分片](../../mapping/criminal/criminal-crime-preparation.md)

《刑法》第22条规定：为了犯罪，准备工具、制造条件的，是犯罪预备。对于预备犯，可以比照既遂犯从轻、减轻处罚或者免除处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十二条。
- 与既有总则模块不重复。
- 未纳入：“为了犯罪”“准备工具”“制造条件”的认定，第二款从宽裁量，预备与未遂、中止的界分。

## 模型核到的边界

- **第22条第一款（构成要件）**：为了犯罪 ∧ （准备工具 ∨ 制造条件） → 犯罪预备成立。

## 算例与边界

- 合取 + 择一：为了犯罪成立时，准备工具与制造条件至少一项成立 → 成立；不是为了犯罪，或两种行为均否定 → 否定；为了犯罪成立时，一种行为未定且另一种成立 → 成立，一种行为未定且另一种否定 → 未定。

## 待法学复核的问题

1. **“为了犯罪”**：主观目的的认定。
2. **“准备工具”“制造条件”**：行为形式。
3. **预备与未遂、中止的界分**：与第23、24条的衔接（第23条、第24条另有模块）。

## 范围与验证

- 模型证明的是第22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CrimePreparationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CrimePreparationCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
