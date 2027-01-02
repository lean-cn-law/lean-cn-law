# 假释考验期满：刑法第85条的法律后果要件

[English](../../en/topics/criminal/criminal-parole-completion.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ParoleCompletionCrime.lean) · [映射分片](../../mapping/criminal/criminal-parole-completion.md)

《刑法》第85条规定：对假释的犯罪分子，在假释考验期限内，依法实行社区矫正，如果没有本法第八十六条规定的情形，假释考验期满，就认为原判刑罚已经执行完毕，并公开予以宣告。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十五条。
- 与既有总则模块不重复。
- 未纳入：“假释考验期满”“本法第八十六条规定的情形”的认定，社区矫正的具体内容与执行、公开宣告程序，第86条撤销假释的情形（另有模块）。

## 模型核到的边界

- **第85条（假释考验期满）**：假释考验期满 ∧ 没有本法第八十六条规定的情形 → 认为原判刑罚已经执行完毕。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“本法第八十六条规定的情形”**：与第86条模块的衔接。
2. **社区矫正**：具体内容与执行（不在本模型）。
3. **“公开予以宣告”**：程序（不在本模型）。

## 范围与验证

- 模型证明的是第85条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ParoleCompletionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ParoleCompletionCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
