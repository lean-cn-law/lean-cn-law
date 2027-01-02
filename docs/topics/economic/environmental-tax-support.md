# 鼓励环保投入与自动监测设备支持：环境保护税法第24条

[English](../../en/topics/economic/environmental-tax-support.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxSupport.lean) · [映射分片](../../mapping/economic/environmental-tax-support.md)

《环境保护税法》第24条规定各级人民政府鼓励纳税人加大环保建设投入，并对污染物自动监测设备投资予以资金和政策支持。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：鼓励、建设投入及资金和政策支持的认定。

## 模型核到的边界

- **第24条**：鼓励纳税人加大环保建设投入 ∧ 对自动监测设备投资予以资金支持 ∧ 对同一投资予以政策支持。

## 算例与边界

- 三项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“资金和政策支持”**：是否与财政补贴、税收优惠等既有制度衔接。
2. **“污染物自动监测设备”**：是否要求符合国家规定和监测规范。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxSupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxSupport.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
