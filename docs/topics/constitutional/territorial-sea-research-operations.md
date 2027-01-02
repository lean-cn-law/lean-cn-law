# 科研海洋作业活动的批准与处理：领海及毗连区法第11条

[English](../../en/topics/constitutional/territorial-sea-research-operations.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/TerritorialSea/ResearchAndMarineOperations.lean) · [映射分片](../../mapping/constitutional/territorial-sea-research-operations.md)

《领海及毗连区法》第11条规定：任何国际组织、外国的组织或者个人，在中华人民共和国领海内进行科学研究、海洋作业等活动，须经中华人民共和国政府或者其有关主管部门批准，遵守中华人民共和国法律、法规。违反前款规定，非法进入中华人民共和国领海进行科学研究、海洋作业等活动的，由中华人民共和国有关机关依法处理。

## 法源与范围

- 《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）。
- 与既有 `TerritorialSea` 模块不重复。
- 未纳入：主体、活动、批准与遵守法律法规、依法处理的认定。

## 模型核到的边界

- **第11条第1款**：国际组织外国组织或个人 ∧ 在中国领海内进行科研海洋作业等活动 ∧ 经批准 ∧ 遵守中国法律法规。
- **第11条第2款**：违反前款规定 ∧ 非法进入中国领海进行科研海洋作业等活动 ∧ 由中国有关机关依法处理。

## 算例与边界

- 两款分别建模，均为合取要件。

## 待法学复核的问题

1. **“科学研究、海洋作业等活动”**：活动范围。
2. **“依法处理”**：处理措施与管辖机关。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/TerritorialSea/ResearchAndMarineOperations.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
