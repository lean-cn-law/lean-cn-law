# 适用范围与遵守义务：计量法第2条

[English](../../en/topics/economic/metrology-scope-compliance.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Metrology/ApplicationScopeAndCompliance.lean) · [映射分片](../../mapping/economic/metrology-scope-compliance.md)

《计量法》第2条规定：在中华人民共和国境内，建立计量基准器具、计量标准器具，进行计量检定，制造、修理、销售、使用计量器具，必须遵守本法。

## 法源与范围

- 《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）。
- 与既有 `Metrology` 模块不重复。
- 未纳入：适用地域、各类计量活动与遵守本法义务的具体认定。

## 模型核到的边界

- **第2条**：在境内 ∧ 建立基准器具 ∧ 建立标准器具 ∧ 进行检定 ∧ 制造修理销售使用器具 ∧ 必须遵守本法。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“境内”**：保税区、港澳台等地域适用。
2. **“计量检定”**：强制检定范围。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Metrology/ApplicationScopeAndCompliance.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
