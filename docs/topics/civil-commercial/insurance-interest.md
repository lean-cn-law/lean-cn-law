# 保险利益的人员范围与合同无效：保险法第31条

[English](../../en/topics/civil-commercial/insurance-interest.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/InsuranceInterest.lean) · [映射分片](../../mapping/civil-commercial/insurance-interest.md)

《保险法》第31条规定投保人具有保险利益的四类人员、被保险人同意的拟制保险利益，以及订立合同时投保人对被保险人不具有保险利益的合同无效。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 分款建模，彼此不重复。
- 未纳入：各项身份关系、同意及保险利益有无的具体认定。

## 模型核到的边界

- **第31条第1款**：本人 / 配偶、子女、父母 / 有抚养、赡养或者扶养关系的家庭其他成员、近亲属 / 与投保人有劳动关系的劳动者，四者之一。
- **第31条第2款**：前款人员之外 ∧ 被保险人同意投保人为其订立合同 → 视为具有保险利益。
- **第31条第3款**：订立合同时 ∧ 投保人对被保险人不具有保险利益 → 合同无效。

## 算例与边界

- 第1款四选一析取：任一项成立即成立；四项均否定时否定；部分未定且无成立时未定。
- 第2、3款为两要件合取：全部成立时成立；任一否定时否定。

## 待法学复核的问题

1. **第(三)项“抚养、赡养或者扶养关系”**：认定标准。
2. **第(四)项“劳动关系”**：事实劳动关系是否纳入。
3. **第2款同意**：同意形式与时点。

## 范围与验证

- 模型证明的是第31条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.InsuranceInterest`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/InsuranceInterest.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
