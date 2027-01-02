# 又犯罪的并罚：刑法第71条的构成要件与前罪未执行刑期计算

[English](../../en/topics/criminal/criminal-combined-punishment-new-crime.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentNewCrimeCrime.lean) · [映射分片](../../mapping/criminal/criminal-combined-punishment-new-crime.md)

《刑法》第71条规定：判决宣告以后，刑罚执行完毕以前，被判刑的犯罪分子又犯罪的，应当对新犯的罪作出判决，把前罪没有执行的刑罚和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十一条。
- 与既有总则模块不重复。
- 未纳入：“判决宣告以后”“刑罚执行完毕以前”“又犯罪”的认定，第69条数罪并罚的总和刑期上限与上升、下降规则。

## 模型核到的边界

- **第71条（构成要件）**：判决宣告以后 ∧ 刑罚执行完毕以前 ∧ 被判刑的犯罪分子又犯罪 → 又犯罪并罚的构成要件成立。
- **第71条（前罪没有执行的刑罚计算）**：已执行刑期 ≤ 前罪原判刑期 ∧ 前罪没有执行的刑罚 + 已执行刑期 = 前罪原判刑期。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 未执行刑期：前罪原判 240 个月、已执行 12 个月时，未执行 228 个月成立，227 与 229 个月否定；已执行 240 个月、未执行 0 个月成立；已执行 241 个月（超过原判）否定。

## 待法学复核的问题

1. **“前罪没有执行的刑罚”**：与第69条并罚规则的衔接。
2. **“又犯罪”**：认定标准。
3. **第69条并罚规则与台账关于第70/71条上限倒挂的线索**：留待第69条模型处理。

## 范围与验证

- 模型证明的是第71条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CombinedPunishmentNewCrimeCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentNewCrimeCrime.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
