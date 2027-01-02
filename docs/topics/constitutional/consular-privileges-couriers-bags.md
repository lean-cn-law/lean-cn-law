# 领事信使、临时信使与机长船长转递领事邮袋：领事特权与豁免条例第11条

[English](../../en/topics/constitutional/consular-privileges-couriers-bags.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/ConsularCouriersAndBags.lean) · [映射分片](../../mapping/constitutional/consular-privileges-couriers-bags.md)

《领事特权与豁免条例》第11条规定领事信使国籍、证明书与人身不可侵犯，临时信使同等豁免，以及商业飞机机长或商业船舶船长转递领事邮袋和领馆接交的规则。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 分款及分句建模，共用各款完整引文。
- 未纳入：证明书、人身不可侵犯、临时豁免、转递与接交的具体认定。

## 模型核到的边界

- **第11条第1款**：国籍 ∧ 非永久居留；信使证明书；人身不受侵犯、不受逮捕拘留。
- **第11条第2款**：临时信使证明书 ∧ 携带期间 ∧ 同等豁免。
- **第11条第3款**：受托转递 ∧ 注明件数证明文件；不得视为信使；经地方人民政府主管机关商定 ∧ 领馆派员接交。

## 算例与边界

- 单要件模型成立/否定/未定；合取模型全部成立时成立，任一否定时否定，其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“同等的豁免”**：临时领事信使豁免范围。
2. **“经与中国地方人民政府主管机关商定”**：地方主管机关范围与商定形式。
3. **“商业船舶船长”**：与机长规则并列的适用条件。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ConsularCouriersAndBags`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ConsularCouriersAndBags.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
