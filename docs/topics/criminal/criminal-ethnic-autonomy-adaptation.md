# 民族自治地方的变通或者补充规定：刑法第90条的三项要件

[English](../../en/topics/criminal/criminal-ethnic-autonomy-adaptation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/EthnicAutonomyAdaptationCrime.lean) · [映射分片](../../mapping/criminal/criminal-ethnic-autonomy-adaptation.md)

《刑法》第90条规定：民族自治地方不能全部适用本法规定的，可以由自治区或者省的人民代表大会根据当地民族的政治、经济、文化的特点和本法规定的基本原则，制定变通或者补充的规定，报请全国人民代表大会常务委员会批准施行。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十条。
- 与既有总则模块不重复。
- 未纳入：“不能全部适用本法规定”“自治区或者省的人民代表大会”“当地民族的政治、经济、文化的特点”“变通或者补充的规定”“批准施行”的认定，本法的批准施行程序。

## 模型核到的边界

- **第90条（变通或者补充规定）**：民族自治地方不能全部适用本法规定 ∧ 由自治区或者省的人民代表大会制定变通或者补充的规定 ∧ 报请全国人民代表大会常务委员会批准施行 → 变通或者补充规定施行。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“不能全部适用本法规定”**：认定标准。
2. **“当地民族的政治、经济、文化的特点”**：认定标准。
3. **“本法规定的基本原则”**：范围。
4. **批准施行程序**：不在本模型。

## 范围与验证

- 模型证明的是第90条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EthnicAutonomyAdaptationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EthnicAutonomyAdaptationCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
