# 部门单位密切协作与专业队伍建设：反电信网络诈骗法第7条

[English](../../en/topics/criminal/anti-telecom-fraud-coordination.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Coordination.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-coordination.md)

《反电信网络诈骗法》第7条规定：有关部门、单位在反电信网络诈骗工作中应当密切协作，实现跨行业、跨地域协同配合、快速联动，加强专业队伍建设，有效打击治理电信网络诈骗活动。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“有关部门、单位”“密切协作”“跨行业、跨地域协同配合、快速联动”“专业队伍建设”的认定。

## 模型核到的边界

- **第7条**：有关部门、单位 ∧ 密切协作 ∧ 跨行业跨地域协同配合快速联动 ∧ 加强专业队伍建设 ∧ 有效打击治理。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“密切协作”**：机制。
2. **“快速联动”**：形式。
3. **“专业队伍建设”**：要求。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Coordination`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Coordination.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
