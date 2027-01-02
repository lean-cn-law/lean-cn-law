# 施行日期：外交特权与豁免条例第29条

[English](../../en/topics/constitutional/diplomatic-privileges-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Commencement.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-commencement.md)

《外交特权与豁免条例》第29条规定本条例自公布之日起施行。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 与既有 `DiplomaticPrivileges` 模块不重复。
- 未纳入：公布日期与施行事实的具体认定。

## 模型核到的边界

- **第29条**：施行日期为公布之日（1986-09-05）∧ 本条例自公布之日起施行。

## 算例与边界

- 日期为 1986-09-05 且施行事实成立时成立；日期不符或施行事实否定时否定；非法日期失败关闭。

## 待法学复核的问题

1. **“公布之日”**：公布载体与生效时点。
2. **施行事实**：公布日与施行日是否重合。

## 范围与验证

- 模型证明的是第29条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Commencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Commencement.lean --check-downstream`：生成 15 个候选（15 有效、0 无效），拦截 15/15，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
