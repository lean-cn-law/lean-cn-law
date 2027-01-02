# 使馆外交人员国籍原则与同意、撤销：外交特权与豁免条例第2条

[English](../../en/topics/constitutional/diplomatic-privileges-personnel-nationality.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticPersonnelNationality.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-personnel-nationality.md)

《外交特权与豁免条例》第2条规定使馆外交人员原则上应具有派遣国国籍，委派中国或第三国国籍人员须征得中国主管机关同意，中国主管机关可随时撤销同意。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 分句建模，共用第2条完整引文。
- 未纳入：国籍、委派、同意与撤销的具体认定；“可以撤销”为裁量性规范。

## 模型核到的边界

- **第一句**：使馆外交人员原则上具有派遣国国籍。
- **第二句**：委派中国或者第三国国籍人员 ∧ 征得中国主管机关同意。
- **第三句**：中国主管机关可以随时撤销同意。

## 算例与边界

- 第一句、第三句为单一要件；第二句为两要件合取。
- 全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“原则上”**：例外情形与举证。
2. **“中国主管机关”**：具体机关与同意形式。
3. **“随时撤销”**：撤销的程序与效力。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticPersonnelNationality`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticPersonnelNationality.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
