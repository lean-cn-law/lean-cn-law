# 减刑程序：刑法第79条的减刑建议、合议庭审理与法定程序要求

[English](../../en/topics/criminal/criminal-commutation-procedure.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/CommutationProcedureCrime.lean) · [映射分片](../../mapping/criminal/criminal-commutation-procedure.md)

《刑法》第79条规定：对于犯罪分子的减刑，由执行机关向中级以上人民法院提出减刑建议书。人民法院应当组成合议庭进行审理，对确有悔改或者立功事实的，裁定予以减刑。非经法定程序不得减刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十九条。
- 与既有模块不重复。
- 未纳入：“执行机关”“中级以上人民法院”“确有悔改或者立功事实”“法定程序”的认定，第78条减刑条件与限度。

## 模型核到的边界

- **第79条（减刑建议、合议庭审理与裁定）**：执行机关向中级以上人民法院提出减刑建议书 ∧ 人民法院组成合议庭进行审理 ∧ 确有悔改或者立功事实 → 应当裁定予以减刑。
- **第79条（非经法定程序不得减刑）**：经法定程序 → 减刑的法定程序要件成立。

## 算例与边界

- 减刑程序三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 法定程序要求：经法定程序成立、未经法定程序否定。

## 待法学复核的问题

1. **“执行机关”**：具体机构。
2. **“中级以上人民法院”**：管辖。
3. **“确有悔改或者立功事实”**：认定标准。
4. **“法定程序”**：具体内容与与第78条的衔接。

## 范围与验证

- 模型证明的是第79条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommutationProcedureCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommutationProcedureCrime.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
