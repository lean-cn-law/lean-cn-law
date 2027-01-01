# 农业投入品包装物与废弃物的回收利用：黑土地保护法第18条

[English](../../en/topics/ecology/black-soil-agricultural-input-waste.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/AgriculturalInputWaste.lean) · [映射分片](../../mapping/ecology/black-soil-agricultural-input-waste.md)

《黑土地保护法》第18条分两款规定农业投入品生产者、经营者和使用者的回收利用义务，以及县级人民政府支持回收处理的职责。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：回收、利用处理及污染防止的具体认定。

## 模型核到的边界

- **第18条第1款**：依法回收 ∧ 资源化利用或者无害化处理 ∧ 不得随意丢弃 ∧ 防止黑土地污染。
- **第18条第2款**：县级人民政府采取措施 ∧ 支持农业投入品包装物、废弃物回收利用或无害化处理。

## 算例与边界

- 第1款四项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款两项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款责任分配**：生产者、经营者、使用者各自回收责任如何划分。
2. **第2款支持措施**：财政补贴、回收网络建设等措施类型。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.AgriculturalInputWaste`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AgriculturalInputWaste.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
