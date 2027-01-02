# 犯罪中止：刑法第24条的构成要件与处罚档次

[English](../../en/topics/criminal/criminal-voluntary-desistance.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/VoluntaryDesistanceCrime.lean) · [映射分片](../../mapping/criminal/criminal-voluntary-desistance.md)

《刑法》第24条规定：在犯罪过程中，自动放弃犯罪或者自动有效地防止犯罪结果发生的，是犯罪中止。对于中止犯，没有造成损害的，应当免除处罚；造成损害的，应当减轻处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十四条。
- 与既有总则模块不重复。
- 未纳入：“在犯罪过程中”“自动放弃犯罪”“自动有效地防止犯罪结果发生”“造成损害”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第24条第一款（构成要件）**：在犯罪过程中 ∧ （自动放弃犯罪 ∨ 自动有效地防止犯罪结果发生） → 犯罪中止成立。
- **第24条第二款（处罚档次）**：犯罪中止成立 ∧ 没有造成损害 → 应当免除处罚；犯罪中止成立 ∧ 造成损害 → 应当减轻处罚；两档互斥。

## 算例与边界

- 合取 + 择一：在犯罪过程中成立时，自动放弃犯罪与自动有效地防止犯罪结果发生至少一项成立 → 成立；不在犯罪过程中，或两种中止方式均否定 → 否定；在犯罪过程中成立时，一种方式未定且另一种成立 → 成立，一种方式未定且另一种否定 → 未定。
- 两档互斥：犯罪中止成立且是否造成损害未定时，两档均为未定。

## 待法学复核的问题

1. **“在犯罪过程中”**：与犯罪预备、未遂的界分。
2. **“自动放弃犯罪”**：任意性与彻底性。
3. **“自动有效地防止犯罪结果发生”**：有效性的认定。
4. **“造成损害”**：范围。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.VoluntaryDesistanceCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/VoluntaryDesistanceCrime.lean --check-downstream`：生成 23 个候选（23 有效、0 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
