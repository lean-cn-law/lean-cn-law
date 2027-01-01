# 发明专利申请的授权决定、登记公告与生效：专利法第39条

[English](../../en/topics/civil-commercial/patent-grant-invention.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantInvention.lean) · [映射分片](../../mapping/civil-commercial/patent-grant-invention.md)

《专利法》第39条规定发明专利申请经实质审查无驳回理由时的授权决定、证书、登记公告及公告日起生效。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：实质审查结果、授权决定、证书、登记公告及生效时点的具体认定。

## 模型核到的边界

- **第39条**：实质审查无驳回理由时，国务院专利行政部门作出授权决定 ∧ 发给发明专利证书 ∧ 登记公告 ∧ 发明专利权自公告之日起生效。

## 算例与边界

- 条件不成立视为未触发而成立；条件成立且四项后果均成立时成立；条件成立而任一后果否定时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“自公告之日起生效”**：公告日是否为授权决定作出日或登记日。
2. **登记与公告“同时”**：登记和公告是否存在时间差及生效认定。

## 范围与验证

- 模型证明的是第39条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantInvention`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantInvention.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
