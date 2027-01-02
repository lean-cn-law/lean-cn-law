# 不合格计量器具致伤亡或重大财产损失的刑事责任：计量法第28条

[English](../../en/topics/economic/metrology-criminal-defective-instruments.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Metrology/CriminalLiabilityForDefectiveInstruments.lean) · [映射分片](../../mapping/economic/metrology-criminal-defective-instruments.md)

《计量法》第28条规定：违反本法规定，制造、修理、销售的计量器具不合格，造成人身伤亡或者重大财产损失的，依照刑法有关规定，对个人或者单位直接责任人员追究刑事责任。

## 法源与范围

- 《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）。
- 与既有 `Metrology` 模块不重复。
- 未纳入：违规、器具不合格、伤亡或重大损失及追究刑责的具体认定。

## 模型核到的边界

- **第28条**：违反本法规定 ∧ 制造修理销售不合格计量器具 ∧ 造成人身伤亡或重大财产损失 ∧ 依照刑法追究直接责任人员刑事责任。

## 算例与边界

- 四要件合取：全部必要条件成立 → 成立；只要一项明确否定 → 否定；无任一要件被否定而有未定 → 未定。

## 待法学复核的问题

1. **“重大财产损失”**：数额标准。
2. **“直接责任人员”**：个人与单位责任区分。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Metrology/CriminalLiabilityForDefectiveInstruments.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
