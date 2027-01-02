# 国务院计量行政部门建立计量基准器具：计量法第5条

[English](../../en/topics/economic/metrology-benchmark-authority.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Metrology/BenchmarkInstrumentsAuthority.lean) · [映射分片](../../mapping/economic/metrology-benchmark-authority.md)

《计量法》第5条规定：国务院计量行政部门负责建立各种计量基准器具，作为统一全国量值的最高依据。

## 法源与范围

- 《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）。
- 与既有 `Metrology` 模块不重复。
- 未纳入：职责主体、基准器具建立与最高依据地位的具体认定。

## 模型核到的边界

- **第5条**：国务院计量行政部门 ∧ 建立各种计量基准器具 ∧ 作为统一全国量值最高依据。

## 算例与边界

- 三要件合取：全部必要条件成立 → 成立；只要一项明确否定 → 否定；无任一要件被否定而有未定 → 未定。

## 待法学复核的问题

1. **“最高依据”**：基准器具溯源与国际比对。
2. **“各种计量基准器具”**：建立程序与批准。

## 范围与验证

- 模型证明的是第5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Metrology/BenchmarkInstrumentsAuthority.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
