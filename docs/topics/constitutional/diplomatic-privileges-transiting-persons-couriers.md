# 过境或逗留人员及第三国外交信使：外交特权与豁免条例第22条

[English](../../en/topics/constitutional/diplomatic-privileges-transiting-persons-couriers.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TransitingPersonsAndCouriers.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-transiting-persons-couriers.md)

《外交特权与豁免条例》第22条规定三类过境或逗留人员享有必需豁免与不受侵犯，以及第三国外交信使及邮袋参照第10、11条办理。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 分款建模，第1款引文含完整列举项。
- 未纳入：三类人员身份、第三国外交信使及参照第10、11条办理的具体认定。

## 模型核到的边界

- **第22条第1款**：途经中国的外国驻第三国外交代表及配偶未成年子女、持有外交签证或护照来中国的外国官员、经中国政府同意的其他外国人士之一。
- **第22条第2款**：途经中国的第三国外交信使及外交邮袋 ∧ 参照第10、11条规定办理。

## 算例与边界

- 第1款三项任一成立即成立；三项均否定时否定。
- 第2款两要件全部成立时成立；任一否定时否定。

## 待法学复核的问题

1. **“未成年子女”**：成年年龄标准。
2. **“外交签证或者外交护照”**：免签国家范围。
3. **“参照第十条、第十一条”**：参照适用与直接适用的界限。

## 范围与验证

- 模型证明的是第22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TransitingPersonsAndCouriers`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TransitingPersonsAndCouriers.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
