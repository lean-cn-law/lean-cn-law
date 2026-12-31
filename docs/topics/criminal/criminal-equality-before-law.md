# 适用法律一律平等：刑法第4条

[English](../../en/topics/criminal/criminal-equality-before-law.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/EqualityBeforeLawCrime.lean) · [映射分片](../../mapping/criminal/criminal-equality-before-law.md)

《刑法》第4条规定：对任何人犯罪，在适用法律上一律平等。不允许任何人有超越法律的特权。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四条。
- 与既有模块不重复。
- 未纳入：“对任何人犯罪”“适用法律上一律平等”“超越法律的特权”的认定，第3条、第5条与具体罪名的构成要件。

## 模型核到的边界

- **第4条第一款（适用法律一律平等）**：对任何人犯罪 → 第4条第一款在适用法律上一律平等的适用对象成立（不因身份而差别适用）。
- **第4条第二款（不允许超越法律的特权）**：不享有超越法律的特权 → 第4条第二款要求成立；享有特权的违反本款。

## 算例与边界

- 第一款：对任何人犯罪成立 → 适用成立；否定 → 否定。
- 第二款：有无特权否定 → 要求成立；有特权成立 → 要求否定（违反）。

## 待法学复核的问题

1. **“适用法律上一律平等”**：具体要求（定罪、量刑、执行）。
2. **“超越法律的特权”**：范围。
3. **与第3条、第5条的关系**：分别建模。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EqualityBeforeLawCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.EqualityBeforeLawCrime.lean --check-downstream`：生成 4 个候选（4 有效、0 无效），拦截 4/4，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
