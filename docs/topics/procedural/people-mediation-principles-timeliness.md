# 调解原则与及时就地调解：人民调解法第21条

[English](../../en/topics/procedural/people-mediation-principles-timeliness.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/MediationPrinciplesAndTimeliness.lean) · [映射分片](../../mapping/procedural/people-mediation-principles-timeliness.md)

《人民调解法》第21条规定调解员调解民间纠纷应坚持原则、明法析理、主持公道，并应及时、就地调解防止矛盾激化。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：原则、明法析理、公道、及时就地及防止矛盾激化的具体认定。

## 模型核到的边界

- **第21条第1款**：坚持原则 ∧ 明法析理 ∧ 主持公道。
- **第21条第2款**：及时 ∧ 就地 ∧ 防止矛盾激化。

## 算例与边界

- 三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“坚持原则”**：原则内容。
2. **“明法析理”**：说明义务标准。
3. **“及时、就地”**：时限与地点标准。

## 范围与验证

- 模型证明的是第21条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediationPrinciplesAndTimeliness`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediationPrinciplesAndTimeliness.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
