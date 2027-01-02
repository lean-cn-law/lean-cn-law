# 用语含义：船舶吨税法第21条

[English](../../en/topics/economic/tonnage-tax-definitions.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/TonnageTax/Definitions.lean) · [映射分片](../../mapping/economic/tonnage-tax-definitions.md)

《船舶吨税法》第21条规定：本法及所附《吨税税目税率表》下列用语的含义：净吨位，是指由船籍国（地区）政府签发或者授权签发的船舶吨位证明书上标明的净吨位。非机动船舶，是指自身没有动力装置，依靠外力驱动的船舶。非机动驳船，是指在船舶登记机关登记为驳船的非机动船舶。捕捞、养殖渔船，是指在中华人民共和国渔业船舶管理部门登记为捕捞船或者养殖船的船舶。拖船，是指专门用于拖（推）动运输船舶的专业作业船舶。吨税执照期限，是指按照公历年、日计算的期间。

## 法源与范围

- 《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）。
- 与既有 `TonnageTax` 模块不重复。
- 未纳入：各项用语含义的具体认定。

## 模型核到的边界

- **第21条**：六项用语法定含义（净吨位、非机动船舶、非机动驳船、捕捞养殖渔船、拖船、吨税执照期限）。

## 算例与边界

- 六要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“净吨位”**：证明书缺失时的核定。
2. **“吨税执照期限”**：公历年、日计算规则。

## 范围与验证

- 模型证明的是第21条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.TonnageTax.Definitions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/TonnageTax/Definitions.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
