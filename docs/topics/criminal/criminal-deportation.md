# 驱逐出境：刑法第35条的二要件

[English](../../en/topics/criminal/criminal-deportation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DeportationCrime.lean) · [映射分片](../../mapping/criminal/criminal-deportation.md)

《刑法》第35条规定：对于犯罪的外国人，可以独立适用或者附加适用驱逐出境。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十五条。
- 与既有模块不重复。
- 未纳入：“外国人”“犯罪”的认定、独立适用与附加适用的具体裁量、与第6条至第12条适用范围的衔接。

## 模型核到的边界

- **第35条（驱逐出境）**：外国人 ∧ 犯罪 → 可以独立适用或者附加适用驱逐出境。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“外国人”**：认定标准（国籍认定）。
2. **独立适用与附加适用**：裁量标准。
3. **与第6条至第12条适用范围**：留待法学复核。

## 范围与验证

- 模型证明的是第35条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DeportationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DeportationCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
