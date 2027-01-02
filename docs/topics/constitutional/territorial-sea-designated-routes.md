# 指定航道与分道通航制：领海及毗连区法第9条

[English](../../en/topics/constitutional/territorial-sea-designated-routes.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/TerritorialSea/DesignatedSeaRoutes.lean) · [映射分片](../../mapping/constitutional/territorial-sea-designated-routes.md)

《领海及毗连区法》第9条规定：为维护航行安全和其他特殊需要，中华人民共和国政府可以要求通过中华人民共和国领海的外国船舶使用指定的航道或者依照规定的分道通航制航行，具体办法由中华人民共和国政府或者其有关主管部门公布。

## 法源与范围

- 《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）。
- 与既有 `TerritorialSea` 模块不重复。
- 未纳入：航行安全需要、指定航道或分道通航制要求与公布主体的具体认定。

## 模型核到的边界

- **第9条**：为航行安全与其他特殊需要 ∧ 要求外国船舶使用指定航道或分道通航制 ∧ 具体办法由政府或主管部门公布。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“其他特殊需要”**：特殊需要范围。
2. **“分道通航制”**：制度内容与国际标准衔接。

## 范围与验证

- 模型证明的是第9条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/TerritorialSea/DesignatedSeaRoutes.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
