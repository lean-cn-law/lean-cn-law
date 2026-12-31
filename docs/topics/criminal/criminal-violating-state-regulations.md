# 违反国家规定的定义：刑法第96条的两类规范

[English](../../en/topics/criminal/criminal-violating-state-regulations.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ViolatingStateRegulationsCrime.lean) · [映射分片](../../mapping/criminal/criminal-violating-state-regulations.md)

《刑法》第96条规定：本法所称违反国家规定，是指违反全国人民代表大会及其常务委员会制定的法律和决定，国务院制定的行政法规、规定的行政措施、发布的决定和命令。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十六条。
- 与既有总则模块不重复。
- 未纳入：“全国人民代表大会及其常务委员会制定的法律和决定”“国务院制定的行政法规、规定的行政措施、发布的决定和命令”的认定，具体规范文件的效力、位阶与适用。

## 模型核到的边界

- **第96条（违反国家规定）**：违反全国人民代表大会及其常务委员会制定的法律和决定 ∨ 违反国务院制定的行政法规、规定的行政措施、发布的决定和命令 → 属于违反国家规定。

## 算例与边界

- 两类择一：任一成立 → 属于违反国家规定；二者均否定 → 不属于；一项未定、另一项否定 → 未定。

## 待法学复核的问题

1. **“法律和决定”**：范围。
2. **“行政法规、规定的行政措施、发布的决定和命令”**：范围。
3. **部门规章、地方性法规是否纳入**：留待法学复核。

## 范围与验证

- 模型证明的是第96条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ViolatingStateRegulationsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ViolatingStateRegulationsCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
