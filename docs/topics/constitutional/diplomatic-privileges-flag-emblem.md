# 使馆馆舍和馆长交通工具上使用派遣国国旗或国徽：外交特权与豁免条例第3条

[English](../../en/topics/constitutional/diplomatic-privileges-flag-emblem.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FlagAndEmblemUse.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-flag-emblem.md)

《外交特权与豁免条例》第3条规定使馆及其馆长有权在使馆馆舍和使馆馆长交通工具上使用派遣国国旗或者国徽。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 与既有 `DiplomaticPrivileges` 模块不重复。
- 未纳入：国旗国徽使用、使馆馆舍及馆长交通工具的具体认定。

## 模型核到的边界

- **第3条**：使用派遣国国旗或国徽 ∧ 在使馆馆舍和馆长交通工具上。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“使馆馆长交通工具”**：车辆范围与登记。
2. **“使用派遣国的国旗或者国徽”**：展示方式与限度。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FlagAndEmblemUse`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FlagAndEmblemUse.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
