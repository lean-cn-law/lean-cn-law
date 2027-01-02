# 对等原则：外交特权与豁免条例第26条

[English](../../en/topics/constitutional/diplomatic-privileges-reciprocity.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Reciprocity.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-reciprocity.md)

《外交特权与豁免条例》第26条规定外国给予中国相应人员特权豁免低于中国给予该国人员时，中国政府根据对等原则可以给予相应特权与豁免。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 与既有 `DiplomaticPrivileges` 模块不重复。
- 未纳入：特权豁免比较、对等原则及相应给予的具体认定；“可以给予”为裁量性规范。

## 模型核到的边界

- **第26条**：外国给予中国特权豁免低于中国给予该国人员 ∧ 中国政府根据对等原则给予相应特权豁免。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“低于”**：如何比较特权与豁免水平。
2. **“相应的外交特权与豁免”**：对等给予的范围与程序。

## 范围与验证

- 模型证明的是第26条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Reciprocity`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Reciprocity.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
