# 故意犯罪：刑法第14条的定义与刑事责任

[English](../../en/topics/criminal/criminal-intentional-crime.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/IntentionalCrime.lean) · [映射分片](../../mapping/criminal/criminal-intentional-crime.md)

《刑法》第14条规定：明知自己的行为会发生危害社会的结果，并且希望或者放任这种结果发生，因而构成犯罪的，是故意犯罪。故意犯罪，应当负刑事责任。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十四条。
- 与既有模块不重复。
- 未纳入：“明知”“希望或者放任”“危害社会的结果”“因而构成犯罪”的认定，第13条犯罪定义与具体罪名的构成要件。

## 模型核到的边界

- **第14条第一款（故意犯罪的定义）**：明知自己的行为会发生危害社会的结果 ∧ 希望或者放任这种结果发生 ∧ 因而构成犯罪 → 是故意犯罪。
- **第14条第二款（故意犯罪应当负刑事责任）**：故意犯罪 → 应当负刑事责任。

## 算例与边界

- 第一款三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“明知”**：认定标准。
2. **“希望或者放任”**：直接故意与间接故意的区分。
3. **“危害社会的结果”**：认定。
4. **与第15条过失犯罪的界限**：留待法学复核。

## 范围与验证

- 模型证明的是第14条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IntentionalCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.IntentionalCrime.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
