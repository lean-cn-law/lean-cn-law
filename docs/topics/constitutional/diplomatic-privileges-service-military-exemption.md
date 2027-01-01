# 免除个人和公共劳务以及军事义务：外交特权与豁免条例第17条

[English](../../en/topics/constitutional/diplomatic-privileges-service-military-exemption.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/ExemptionFromServicesAndMilitaryObligations.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-service-military-exemption.md)

《外交特权与豁免条例》第17条规定外交代表免除一切个人和公共劳务以及军事义务。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 与既有 `DiplomaticPrivileges` 模块不重复。
- 未纳入：外交代表身份、劳务与军事义务范围的具体认定。

## 模型核到的边界

- **第17条**：外交代表免除一切个人和公共劳务以及军事义务。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“一切个人和公共劳务”**：劳务类型与例外。
2. **“军事义务”**：与兵役、防卫义务的衔接。

## 范围与验证

- 模型证明的是第17条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.ExemptionFromServicesAndMilitaryObligations`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/ExemptionFromServicesAndMilitaryObligations.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
