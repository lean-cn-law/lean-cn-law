# 特殊群体参加全民健身活动的关心与保障：体育法第23条

[English](../../en/topics/administrative/sports-special-groups-fitness-support.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SpecialGroupsFitnessSupport.lean) · [映射分片](../../mapping/administrative/sports-special-groups-fitness-support.md)

《体育法》第23条规定：全社会应当关心和支持未成年人、妇女、老年人、残疾人参加全民健身活动。各级人民政府应当采取措施，为未成年人、妇女、老年人、残疾人安全参加全民健身活动提供便利和保障。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：关心、支持、措施、便利与保障的具体认定。

## 模型核到的边界

- **第23条**：全社会关心和支持特殊群体参加全民健身活动 ∧ 各级人民政府采取措施 ∧ 为特殊群体安全参加健身活动提供便利和保障。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“安全参加”**：安全标准与便利措施。
2. **“全社会”**：义务主体的认定。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
