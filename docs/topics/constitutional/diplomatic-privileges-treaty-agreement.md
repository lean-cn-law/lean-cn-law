# 国际条约与外交特权豁免协议的优先适用：外交特权与豁免条例第27条

[English](../../en/topics/constitutional/diplomatic-privileges-treaty-agreement.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TreatyAndAgreementPriority.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-treaty-agreement.md)

《外交特权与豁免条例》第27条规定国际条约或外交特权豁免协议另有规定时，分别按照条约或协议办理。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 分款建模，彼此不重复。
- 未纳入：条约协议规定、办理执行与保留条款的具体认定。

## 模型核到的边界

- **第27条第1款**：条约另有规定 ∧ 按条约规定办理 ∧ 非中国声明保留条款。
- **第27条第2款**：外交特权与豁免协议另有规定 ∧ 按协议规定执行。

## 算例与边界

- 第1款三要件、第2款两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“中国声明保留的条款”**：保留条款的识别与效果。
2. **“外交特权与豁免协议”**：双边协议与条约的关系。

## 范围与验证

- 模型证明的是第27条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TreatyAndAgreementPriority`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TreatyAndAgreementPriority.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
