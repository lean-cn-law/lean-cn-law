# 外交信使、临时信使与机长转递外交邮袋：外交特权与豁免条例第11条

[English](../../en/topics/constitutional/diplomatic-privileges-couriers-bags.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticCouriersAndBags.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-couriers-bags.md)

《外交特权与豁免条例》第11条规定外交信使证明书与人身不可侵犯、临时信使同等豁免，以及商业飞机机长受托转递外交邮袋的规则。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 分款及分句建模，共用各款完整引文。
- 未纳入：证明书、不可侵犯、临时豁免、机长转递与接交的具体认定。

## 模型核到的边界

- **第11条第1款**：信使证明书；人身不受侵犯、不受逮捕或拘留。
- **第11条第2款**：临时信使证明书 ∧ 携带期间 ∧ 同等豁免。
- **第11条第3款**：机长受托转递 ∧ 注明件数证明文件；不得视为信使；使馆派员接交。

## 算例与边界

- 单要件模型成立/否定/未定；合取模型全部成立时成立，任一否定时否定，其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“信使证明书”**：证明书形式与核验。
2. **“同等的豁免”**：临时信使豁免范围。
3. **“不得视为外交信使”**：机长法律地位。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticCouriersAndBags`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticCouriersAndBags.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
