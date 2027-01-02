# 程序法律适用补充：外国国家豁免法第16条

[English](../../en/topics/constitutional/foreign-state-immunity-procedural-fallback.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Immunity/ProceduralFallback.lean) · [映射分片](../../mapping/constitutional/foreign-state-immunity-procedural-fallback.md)

《外国国家豁免法》第16条规定：对于外国国家及其财产民事案件的审判和执行程序，本法没有规定的，适用中华人民共和国的民事诉讼法律以及其他相关法律的规定。

## 法源与范围

- 《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）。
- 与既有 `Immunity` 模块不重复。
- 未纳入：涉外审执程序、本法无规定与补充适用的具体认定。

## 模型核到的边界

- **第16条**：涉外国家及其财产民事案件审执程序 ∧ 本法没有规定 ∧ 适用中国民事诉讼法律及其他相关法律。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“本法没有规定”**：与本法的其他条款衔接。
2. **“其他相关法律”**：范围与适用顺位。

## 范围与验证

- 模型证明的是第16条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Immunity/ProceduralFallback.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
