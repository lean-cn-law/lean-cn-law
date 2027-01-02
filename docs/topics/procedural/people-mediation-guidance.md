# 司法行政部门指导与基层人民法院业务指导：人民调解法第5条

[English](../../en/topics/procedural/people-mediation-guidance.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/Guidance.lean) · [映射分片](../../mapping/procedural/people-mediation-guidance.md)

《人民调解法》第5条规定国务院司法行政部门指导全国人民调解工作、县级以上地方人民政府司法行政部门指导本行政区域人民调解工作，以及基层人民法院对调解民间纠纷进行业务指导。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：指导主体职责与业务指导内容的具体认定。

## 模型核到的边界

- **第5条第1款第一句**：国务院司法行政部门指导全国工作。
- **第5条第1款第二句**：县级以上地方司法行政部门指导本行政区域工作。
- **第5条第2款**：基层人民法院对调解民间纠纷进行业务指导。

## 算例与边界

- 各模型为单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“指导”**：指导方式与法律效果。
2. **“业务指导”**：与司法行政指导的关系。

## 范围与验证

- 模型证明的是第5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.Guidance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Guidance.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
