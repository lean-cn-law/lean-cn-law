# 实施依赖型专利的交叉强制许可：专利法第56条

[English](../../en/topics/civil-commercial/patent-dependent-compulsory-license.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDependentCompulsoryLicense.lean) · [映射分片](../../mapping/civil-commercial/patent-dependent-compulsory-license.md)

《专利法》第56条分两款规定后一专利重大技术进步且实施依赖前一专利时的强制许可，以及已给予前许可时对后一专利的交叉强制许可。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `PatentCompulsoryLicense` 等模块不重复。
- 未纳入：显著经济意义重大技术进步、实施依赖、申请及许可行为的具体认定。

## 模型核到的边界

- **第56条第1款**：后一专利显著经济意义重大技术进步 ∧ 实施依赖前一专利 ∧ 后一专利权人申请时，可给予实施前一专利的强制许可。
- **第56条第2款**：已依前款给予实施前一专利强制许可 ∧ 前一专利权人申请时，可给予实施后一专利的强制许可。

## 算例与边界

- 前提不成立视为未触发而成立；前提均成立且授权时成立；前提均成立而未授权时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“显著经济意义的重大技术进步”**：判断主体、标准与与后续实施强制许可条件的关系。
2. **“有赖于前一发明或者实用新型的实施”**：事实依赖还是法律上必要实施。

## 范围与验证

- 模型证明的是第56条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDependentCompulsoryLicense`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDependentCompulsoryLicense.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
