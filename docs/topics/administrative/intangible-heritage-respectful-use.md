# 尊重形式与内涵、禁止歪曲贬损使用：非物质文化遗产法第5条

[English](../../en/topics/administrative/intangible-heritage-respectful-use.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/RespectfulUseAndProhibition.lean) · [映射分片](../../mapping/administrative/intangible-heritage-respectful-use.md)

《非物质文化遗产法》第5条规定使用非物质文化遗产应当尊重其形式和内涵，并禁止以歪曲、贬损等方式使用。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 分款建模，彼此不重复。
- 未纳入：使用行为、尊重形式与内涵及歪曲贬损方式的具体认定。

## 模型核到的边界

- **第5条第1款**：使用非物质文化遗产 ∧ 尊重其形式和内涵。
- **第5条第2款**：不存在以歪曲或者贬损等方式使用。

## 算例与边界

- 第1款两要件成立时成立；第2款歪曲或贬损任一成立时否定。

## 待法学复核的问题

1. **“形式和内涵”**：尊重义务的判断标准。
2. **“歪曲、贬损等方式”**：兜底“等”的范围。

## 范围与验证

- 模型证明的是第5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.RespectfulUseAndProhibition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/RespectfulUseAndProhibition.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
