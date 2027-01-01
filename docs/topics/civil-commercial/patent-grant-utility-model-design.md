# 实用新型和外观设计专利申请的初步审查授权与生效：专利法第40条

[English](../../en/topics/civil-commercial/patent-grant-utility-model-design.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantUtilityModelDesign.lean) · [映射分片](../../mapping/civil-commercial/patent-grant-utility-model-design.md)

《专利法》第40条规定实用新型和外观设计专利申请经初步审查无驳回理由时的授权决定、证书、登记公告及公告日起生效。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：初步审查结果、授权决定、证书、登记公告及生效时点的具体认定。

## 模型核到的边界

- **第40条**：初步审查无驳回理由时，国务院专利行政部门作出授权决定 ∧ 发给相应证书 ∧ 登记公告 ∧ 实用新型或外观设计专利权自公告之日起生效。

## 算例与边界

- 条件不成立视为未触发而成立；条件成立且四项后果均成立时成立；条件成立而任一后果否定时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“初步审查”**：审查范围与与国家知识产权局审查指南的衔接。
2. **实用新型/外观设计专利权评价报告**：与第66条评价报告制度的区别。

## 范围与验证

- 模型证明的是第40条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantUtilityModelDesign`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantUtilityModelDesign.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
