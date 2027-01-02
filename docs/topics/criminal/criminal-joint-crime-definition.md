# 共同犯罪：刑法第25条的成立要件与共同过失犯罪的排除

[English](../../en/topics/criminal/criminal-joint-crime-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/JointCrimeDefinitionCrime.lean) · [映射分片](../../mapping/criminal/criminal-joint-crime-definition.md)

《刑法》第25条规定：共同犯罪是指二人以上共同故意犯罪。二人以上共同过失犯罪，不以共同犯罪论处；应当负刑事责任的，按照他们所犯的罪分别处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十五条。
- 与既有总则模块不重复。
- 未纳入：“二人以上”“共同故意犯罪”“共同过失犯罪”“应当负刑事责任”的认定，共同犯罪人的分类与第26条至第29条处罚原则，“分别处罚”的裁量。

## 模型核到的边界

- **第25条第一款（共同犯罪）**：二人以上 ∧ 共同故意犯罪 → 共同犯罪成立。
- **第25条第二款（共同过失犯罪排除）**：二人以上 ∧ 共同过失犯罪 → 不以共同犯罪论处。

## 算例与边界

- 第一款：二要件均成立 → 共同犯罪成立；任一要件否定 → 不成立；无任何要件被明确否定而有未定 → 未定。
- 第二款：二要件均成立 → 不以共同犯罪论处；任一要件否定 → 排除不成立；无任何要件被明确否定而有未定 → 未定。

## 待法学复核的问题

1. **“二人以上”**：单位犯罪情形下的共同犯罪与第30、31条的衔接。
2. **“共同故意犯罪”**：共同故意的认定。
3. **“共同过失犯罪”**：认定标准与“分别处罚”原则的衔接。
4. **共同犯罪人分类与处罚原则**：不在本模型。

## 范围与验证

- 模型证明的是第25条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.JointCrimeDefinitionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/JointCrimeDefinitionCrime.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
