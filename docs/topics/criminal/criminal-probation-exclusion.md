# 累犯和犯罪集团的首要分子不适用缓刑：刑法第74条的排除要件

[English](../../en/topics/criminal/criminal-probation-exclusion.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProbationExclusionCrime.lean) · [映射分片](../../mapping/criminal/criminal-probation-exclusion.md)

《刑法》第74条规定：对于累犯和犯罪集团的首要分子，不适用缓刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十四条。
- 与既有总则模块不重复。
- 未纳入：“累犯”“犯罪集团”“首要分子”的认定，第72条缓刑适用条件、第73条考验期限、第65条与第66条累犯规定、第26条犯罪集团规定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第74条（缓刑排除）**：累犯 ∨ 犯罪集团的首要分子 → 不适用缓刑。

## 算例与边界

- 择一要件：累犯或首要分子之一成立 → 不适用缓刑；二者均否定 → 排除不成立；一项未定、另一项否定 → 未定。

## 待法学复核的问题

1. **“累犯”**：第65条、第66条的衔接。
2. **“犯罪集团的首要分子”**：第26条第2、3款的衔接。
3. **与第72条缓刑条件的交叉**：不在本模型。

## 范围与验证

- 模型证明的是第74条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationExclusionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationExclusionCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
