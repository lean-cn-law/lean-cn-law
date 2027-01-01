# 畜禽粪污无害化处理和资源化利用：黑土地保护法第19条

[English](../../en/topics/ecology/black-soil-livestock-manure.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/LivestockManure.lean) · [映射分片](../../mapping/ecology/black-soil-livestock-manure.md)

《黑土地保护法》第19条分两款规定畜禽养殖单位和个人的粪污处理利用义务及县级以上人民政府支持职责。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：无害化处理、资源化利用及还田重点的具体认定。

## 模型核到的边界

- **第19条第1款**：无害化处理 ∧ 资源化利用 ∧ 以就地就近还田利用为重点 ∧ 促进黑土地绿色种养循环农业发展。
- **第19条第2款**：县级以上人民政府支持无害化处理 ∧ 支持资源化利用。

## 算例与边界

- 第1款四项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款两项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“科学开展”**：粪污处理技术标准及认定。
2. **第1款“就地就近还田利用为重点”**：还田比例要求及运输半径。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.LivestockManure`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/LivestockManure.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
