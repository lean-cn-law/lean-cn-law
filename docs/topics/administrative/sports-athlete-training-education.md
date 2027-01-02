# 运动员培养、教育与义务：体育法第42条

[English](../../en/topics/administrative/sports-athlete-training-education.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/AthleteTrainingAndEducation.lean) · [映射分片](../../mapping/administrative/sports-athlete-training-education.md)

《体育法》第42条规定：国家加强对运动员的培养和管理，对运动员进行爱国主义、集体主义和社会主义教育，以及道德、纪律和法治教育。运动员应当积极参加训练和竞赛，团结协作，勇于奉献，顽强拼搏，不断提高竞技水平。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：教育培训内容与运动员义务各项的具体认定。

## 模型核到的边界

- **第42条**：加强培养和管理 ∧ 开展思想、道德、纪律和法治教育 ∧ 积极参加训练竞赛 ∧ 团结协作 ∧ 勇于奉献 ∧ 顽强拼搏 ∧ 不断提高竞技水平。

## 算例与边界

- 七要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“爱国主义、集体主义和社会主义教育”**：内容与考核。
2. **“勇于奉献，顽强拼搏”**：运动员义务的约束力。

## 范围与验证

- 模型证明的是第42条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
