# 立法目的：外交特权与豁免条例第1条

[English](../../en/topics/constitutional/diplomatic-privileges-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Purpose.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-purpose.md)

《外交特权与豁免条例》第1条规定：为确定外国驻中国使馆和使馆人员的外交特权与豁免，便于外国驻中国使馆代表其国家有效地执行职务，特制定本条例。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 与既有 `DiplomaticPrivileges` 模块不重复。
- 未纳入：两项目的实现及具体认定。

## 模型核到的边界

- **第1条**：确定外国驻中国使馆和使馆人员外交特权与豁免 ∧ 便于外国驻中国使馆代表其国家有效执行职务。

## 算例与边界

- 两项目的全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“使馆人员”**：范围与后续定义条款衔接。
2. **“有效地执行职务”**：目的条款的解释作用。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Purpose.lean --check-downstream`：生成 5 个候选（5 有效、0 无效），拦截 5/5，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
