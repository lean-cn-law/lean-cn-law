# 没收财产的范围与禁止：刑法第59条的构成要件

[English](../../en/topics/criminal/criminal-confiscation-property-scope.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ConfiscationPropertyScopeCrime.lean) · [映射分片](../../mapping/criminal/criminal-confiscation-property-scope.md)

《刑法》第59条规定：没收财产是没收犯罪分子个人所有财产的一部或者全部。没收全部财产的，应当对犯罪分子个人及其扶养的家属保留必需的生活费用。在判处没收财产的时候，不得没收属于犯罪分子家属所有或者应有的财产。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第五十九条。
- 与既有总则模块不重复。
- 未纳入：“个人所有财产”“一部或者全部”“必需的生活费用”“扶养的家属”“家属所有或者应有的财产”的认定，第60条以没收财产偿还正当债务的规定，没收财产的执行程序，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第59条第一款前段（没收范围）**：没收犯罪分子个人所有财产的一部 ∨ 没收犯罪分子个人所有财产的全部 → 属于没收财产的范围。
- **第59条第一款后段（保留生活费用）**：没收全部财产 ∧ 未对犯罪分子个人及其扶养的家属保留必需的生活费用 → 违反保留义务。
- **第59条第二款（禁止没收家属财产）**：在判处没收财产的时候 ∧ 没收属于犯罪分子家属所有或者应有的财产 → 违反禁止性规定。

## 算例与边界

- 没收范围：没收一部或全部之一成立 → 属于范围；二者均否定 → 不属于；一项未定、另一项否定 → 未定。
- 保留义务违反与禁止性规定违反均为二要件合取：任一要件否定 → 不构成违反；无任何要件被明确否定而有未定 → 未定。

## 待法学复核的问题

1. **“个人所有财产”“一部或者全部”**：范围。
2. **“必需的生活费用”**：标准。
3. **“家属所有或者应有的财产”**：范围。
4. **第60条以没收财产偿还正当债务的规定**：不在本模型。

## 范围与验证

- 模型证明的是第59条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ConfiscationPropertyScopeCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ConfiscationPropertyScopeCrime.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
