# 特别累犯：刑法第66条的构成要件

[English](../../en/topics/criminal/criminal-special-recidivism.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SpecialRecidivismCrime.lean) · [映射分片](../../mapping/criminal/criminal-special-recidivism.md)

《刑法》第66条规定：危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪的犯罪分子，在刑罚执行完毕或者赦免以后，在任何时候再犯上述任一类罪的，都以累犯论处。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十六条。
- 与既有总则模块不重复。
- 未纳入：“危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪”“刑罚执行完毕或者赦免”“再犯上述任一类罪”的认定，第65条一般累犯、第67条自首、第68条立功，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第66条（特别累犯）**：前罪属于危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪 ∧ 在刑罚执行完毕或者赦免以后 ∧ 在任何时候再犯上述任一类罪 → 以累犯论处。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；有未定 → 未定；全部成立 → 成立。
- 本条不设时间限制（“在任何时候”），与第65条一般累犯“五年以内”不同（第65条不在本模型）。

## 待法学复核的问题

1. **“危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪”**：范围与具体罪名。
2. **“刑罚执行完毕或者赦免”**：认定标准。
3. **“在任何时候再犯上述任一类罪”**：与第65条一般累犯的衔接。

## 范围与验证

- 模型证明的是第66条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SpecialRecidivismCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SpecialRecidivismCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
