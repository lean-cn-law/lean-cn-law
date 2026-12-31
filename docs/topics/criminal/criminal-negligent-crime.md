# 过失犯罪：刑法第15条的定义与刑事责任

[English](../../en/topics/criminal/criminal-negligent-crime.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/NegligentCrime.lean) · [映射分片](../../mapping/criminal/criminal-negligent-crime.md)

《刑法》第15条规定：应当预见自己的行为可能发生危害社会的结果，因为疏忽大意而没有预见，或者已经预见而轻信能够避免，以致发生这种结果的，是过失犯罪。过失犯罪，法律有规定的才负刑事责任。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十五条。
- 与既有模块不重复。
- 未纳入：“应当预见”“疏忽大意而没有预见”“轻信能够避免”“危害社会的结果”“法律有规定”的认定，具体罪名的构成要件。

## 模型核到的边界

- **第15条第一款（过失犯罪的定义）**：应当预见 ∧ （疏忽大意而没有预见 或者 已经预见而轻信能够避免） ∧ 发生结果 → 是过失犯罪。
- **第15条第二款（法律有规定的才负刑事责任）**：过失犯罪 ∧ 法律有规定 → 才负刑事责任。

## 算例与边界

- 疏忽大意与过于自信两种过失择一；两者均否定时否定。

## 待法学复核的问题

1. **“应当预见”**：预见义务的判断标准。
2. **“疏忽大意”与“轻信能够避免”**：认定。
3. **“法律有规定”**：具体罪名范围。
4. **与第14条故意犯罪的界限**：留待法学复核。

## 范围与验证

- 模型证明的是第15条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.NegligentCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.NegligentCrime.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
