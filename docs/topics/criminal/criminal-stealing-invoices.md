# 盗窃、骗取增值税专用发票：刑法第210条的构成要件与罪名转致

[English](../../en/topics/criminal/criminal-stealing-invoices.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/StealingInvoicesCrime.lean) · [映射分片](../../mapping/criminal/criminal-stealing-invoices.md)

《刑法》第210条规定：盗窃增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票的，依照本法第二百六十四条的规定定罪处罚。使用欺骗手段骗取增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票的，依照本法第二百六十六条的规定定罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百一十条。
- 与既有模块不重复。
- 未纳入：“盗窃”“使用欺骗手段骗取”“增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票”的认定，第264条、第266条的定量标准与量刑。

## 模型核到的边界

- **第210条第一款（盗窃发票）**：盗窃 ∧ 增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票 → 依照第264条的规定定罪处罚。
- **第210条第二款（骗取发票）**：使用欺骗手段 ∧ 骗取增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票 → 依照第266条的规定定罪处罚。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 转致成立。

## 待法学复核的问题

1. **“盗窃”**：行为形式。
2. **“使用欺骗手段骗取”**：行为形式。
3. **“可以用于骗取出口退税、抵扣税款的其他发票”**：范围。
4. **第264条、第266条的衔接**：不在本模型。

## 范围与验证

- 模型证明的是第210条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StealingInvoicesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StealingInvoicesCrime.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
