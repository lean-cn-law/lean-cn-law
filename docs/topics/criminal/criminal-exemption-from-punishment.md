# 免予刑事处罚：刑法第37条的二要件

[English](../../en/topics/criminal/criminal-exemption-from-punishment.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ExemptionFromPunishmentCrime.lean) · [映射分片](../../mapping/criminal/criminal-exemption-from-punishment.md)

《刑法》第37条规定：对于犯罪情节轻微不需要判处刑罚的，可以免予刑事处罚，但是可以根据案件的不同情况，予以训诫或者责令具结悔过、赔礼道歉、赔偿损失，或者由主管部门予以行政处罚或者行政处分。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十七条。
- 与既有总则模块不重复。
- 未纳入：“犯罪情节轻微”“不需要判处刑罚”的认定，“可以”的裁量，训诫、责令具结悔过、赔礼道歉、赔偿损失或者由主管部门予以行政处罚或者行政处分等非刑罚处置措施。

## 模型核到的边界

- **第37条（免予刑事处罚）**：犯罪情节轻微 ∧ 不需要判处刑罚 → 可以免予刑事处罚。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“犯罪情节轻微”**：认定标准。
2. **“不需要判处刑罚”**：认定标准。
3. **“可以免予刑事处罚”的裁量**：裁量标准（不在本模型）。
4. **非刑罚处置措施**：训诫、具结悔过等（不在本模型）。

## 范围与验证

- 模型证明的是第37条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ExemptionFromPunishmentCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ExemptionFromPunishmentCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
