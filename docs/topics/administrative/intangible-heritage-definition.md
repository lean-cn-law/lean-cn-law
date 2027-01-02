# 非物质文化遗产的定义与文物保护法衔接：非物质文化遗产法第2条

[English](../../en/topics/administrative/intangible-heritage-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/Definition.lean) · [映射分片](../../mapping/administrative/intangible-heritage-definition.md)

《非物质文化遗产法》第2条界定非物质文化遗产，并列举六类表现形式及相关实物和场所；属于非遗组成部分的实物和场所凡属文物的适用文物保护法。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 分款建模，第1款引文含完整列举项。
- 未纳入：各项定义要件的具体认定。

## 模型核到的边界

- **第2条第1款**：世代相传 ∧ 视为文化遗产组成部分 ∧ 传统文化表现形式或相关实物场所 ∧ 属于列举范围。
- **第2条第2款**：非遗组成部分的实物场所 ∧ 凡属文物 ∧ 适用文物保护法。

## 算例与边界

- 各款合取要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“视为其文化遗产组成部分”**：社区认同与非主观标准。
2. **第(六)项兜底**：“其他非物质文化遗产”的范围。
3. **第2款衔接**：文物与非遗交叉时的法律适用。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.Definition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/Definition.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
