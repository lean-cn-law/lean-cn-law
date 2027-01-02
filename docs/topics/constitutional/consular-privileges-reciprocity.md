# 对等原则：领事特权与豁免条例第26条

[English](../../en/topics/constitutional/consular-privileges-reciprocity.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/Reciprocity.lean) · [映射分片](../../mapping/constitutional/consular-privileges-reciprocity.md)

《领事特权与豁免条例》第26条规定外国给予中国相应人员领事特权豁免不同于中国给予该国人员时，中国政府根据对等原则可以给予相应领事特权与豁免。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 与既有 `ConsularPrivileges` 模块不重复。
- 未纳入：特权豁免差异比较、对等原则及相应给予的具体认定；“可以给予”为裁量性规范。

## 模型核到的边界

- **第26条**：外国给予中国相应人员特权豁免不同于中国给予该国人员 ∧ 中国政府根据对等原则给予相应特权豁免。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“不同于”**：差异比较标准。
2. **“相应的领事特权与豁免”**：对等给予范围与程序。

## 范围与验证

- 模型证明的是第26条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.Reciprocity`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/Reciprocity.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
