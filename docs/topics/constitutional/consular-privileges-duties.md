# 享有领事特权与豁免人员的义务：领事特权与豁免条例第24条

[English](../../en/topics/constitutional/consular-privileges-duties.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/DutiesOfPersonsEnjoyingPrivileges.lean) · [映射分片](../../mapping/constitutional/consular-privileges-duties.md)

《领事特权与豁免条例》第24条规定享有领事特权与豁免的人员应当尊重中国法律法规、不得干涉中国内政、不得将馆舍寓所充作与执行领事职务不相符合的用途。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 与既有 `ConsularPrivileges` 模块不重复。
- 未纳入：尊重法律法规、不干涉内政及不相符用途的具体认定。

## 模型核到的边界

- **第24条**：尊重中国法律法规 ∧ 不干涉中国内政 ∧ 不将馆舍寓所充作与执行领事职务不相符合用途。

## 算例与边界

- 三项全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“尊重中国的法律、法规”**：义务性质与违反后果。
2. **“与执行领事职务不相符合的用途”**：判断标准。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.DutiesOfPersonsEnjoyingPrivileges`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/DutiesOfPersonsEnjoyingPrivileges.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
