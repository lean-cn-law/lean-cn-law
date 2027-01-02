# 附则：刑法第452条（施行日期与附件所列决定的废止、保留）

[English](../../en/topics/criminal/criminal-supplementary-provisions.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SupplementaryProvisionsCrime.lean) · [映射分片](../../mapping/criminal/criminal-supplementary-provisions.md)

《刑法》第452条规定：本法自1997年10月1日起施行。列于本法附件一的全国人民代表大会常务委员会制定的条例、补充规定和决定，已纳入本法或者已不适用，自本法施行之日起，予以废止。列于本法附件二的全国人民代表大会常务委员会制定的补充规定和决定予以保留。其中，有关行政处罚和行政措施的规定继续有效；有关刑事责任的规定已纳入本法，自本法施行之日起，适用本法规定。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百五十二条。
- 与既有模块不重复。
- 未纳入：施行日期“自1997年10月1日起施行”（确定日期事实）；“附件一/附件二所列决定”的具体清单、“已纳入本法或者已不适用”“有关行政处罚和行政措施”“有关刑事责任”的认定。

## 模型核到的边界

- **第452条第二款（附件一决定废止）**：列于本法附件一 ∧ 已纳入本法或者已不适用 → 自本法施行之日起予以废止。
- **第452条第三款（附件二决定保留）**：列于本法附件二 → 予以保留。
- **第452条第三款（行政处罚和行政措施规定继续有效）**：列于本法附件二 ∧ 有关行政处罚和行政措施的规定 → 继续有效。
- **第452条第三款（刑事责任规定适用本法）**：列于本法附件二 ∧ 有关刑事责任的规定已纳入本法 → 自本法施行之日起适用本法规定。

## 算例与边界

- 各款合取要件：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **附件一、附件二所列决定的具体清单**：留待法学复核。
2. **“已纳入本法或者已不适用”**：认定。
3. **“有关行政处罚和行政措施”与“有关刑事责任”的划分**：依据具体决定内容核定。

## 范围与验证

- 模型证明的是第452条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryProvisionsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryProvisionsCrime.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
