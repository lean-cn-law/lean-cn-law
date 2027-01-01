# 罪刑法定原则：刑法第3条

[English](../../en/topics/criminal/criminal-legality-principle.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/LegalityPrincipleCrime.lean) · [映射分片](../../mapping/criminal/criminal-legality-principle.md)

《刑法》第3条规定：法律明文规定为犯罪行为的，依照法律定罪处刑；法律没有明文规定为犯罪行为的，不得定罪处刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三条。
- 与既有模块不重复。
- 未纳入：“法律明文规定”的范围、法律解释（含类推禁止）与具体罪名的构成要件。

## 模型核到的边界

- **第3条（罪刑法定）**：法律明文规定为犯罪行为 → 依照法律定罪处刑；法律没有明文规定为犯罪行为 → 不得定罪处刑；两档互斥且穷尽。

## 算例与边界

- 法律明文规定成立 → 第一档成立、第二档否定；未明文规定 → 第二档成立；未定 → 两档均未定。

## 待法学复核的问题

1. **“法律明文规定”**：范围（法律、司法解释）。
2. **禁止类推与解释方法**：留待法学复核。
3. **与其他原则（第4条、第5条）的关系**：分别建模。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LegalityPrincipleCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.LegalityPrincipleCrime.lean --check-downstream`：生成 5 个候选（5 有效、0 无效），拦截 5/5，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
