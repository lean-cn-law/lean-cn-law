# 体育教师与体育教练员：体育法第31条

[English](../../en/topics/administrative/sports-pe-teachers-coaches.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/PhysicalEducationTeachersAndCoaches.lean) · [映射分片](../../mapping/administrative/sports-pe-teachers-coaches.md)

《体育法》第31条规定：学校应当按照国家有关规定，配足合格的体育教师，保障体育教师享受与其他学科教师同等待遇。学校可以设立体育教练员岗位。学校优先聘用符合相关条件的优秀退役运动员从事学校体育教学、训练活动。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：体育教师、同等待遇、教练员岗位与退役运动员聘用的具体认定。

## 模型核到的边界

- **第31条**：配足合格体育教师 ∧ 保障同等待遇 ∧ 可以设立体育教练员岗位 ∧ 优先聘用符合条件的优秀退役运动员。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“可以设立”**：授权性规范的效力。
2. **“优秀退役运动员”**：认定条件。

## 范围与验证

- 模型证明的是第31条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
