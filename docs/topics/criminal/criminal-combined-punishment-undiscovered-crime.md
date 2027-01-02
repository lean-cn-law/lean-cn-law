# 发现漏罪的并罚：刑法第70条的构成要件与已执行刑期计算

[English](../../en/topics/criminal/criminal-combined-punishment-undiscovered-crime.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentUndiscoveredCrime.lean) · [映射分片](../../mapping/criminal/criminal-combined-punishment-undiscovered-crime.md)

《刑法》第70条规定：判决宣告以后，刑罚执行完毕以前，发现被判刑的犯罪分子在判决宣告以前还有其他罪没有判决的，应当对新发现的罪作出判决，把前后两个判决所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。已经执行的刑期，应当计算在新判决决定的刑期以内。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十条。
- 与既有总则模块不重复。
- 未纳入：“判决宣告以后”“刑罚执行完毕以前”“发现漏罪”的认定，第69条数罪并罚的总和刑期上限与上升、下降规则。

## 模型核到的边界

- **第70条（构成要件）**：判决宣告以后 ∧ 刑罚执行完毕以前 ∧ 发现被判刑的犯罪分子在判决宣告以前还有其他罪没有判决 → 发现漏罪并罚的构成要件成立。
- **第70条后段（已执行刑期计算）**：已执行刑期 ≤ 新判决决定刑期 ∧ 尚未执行月数 + 已执行刑期 = 新判决决定刑期。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 刑期计算：新判决决定 60 个月、已执行 12 个月时，尚未执行 48 个月成立，47 与 49 个月否定；已执行 60 个月、尚未执行 0 个月成立；已执行 61 个月（超过新判决决定刑期）否定。

## 待法学复核的问题

1. **“判决宣告以后，刑罚执行完毕以前”**：时点认定。
2. **“发现漏罪”**：认定标准。
3. **第69条并罚规则**：与台账关于第70/71条上限倒挂线索的衔接，留待第69条模型处理。

## 范围与验证

- 模型证明的是第70条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CombinedPunishmentUndiscoveredCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentUndiscoveredCrime.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
