# 债权人会议决议通过、撤销请求与约束力：企业破产法第64条

[English](../../en/topics/civil-commercial/bankruptcy-creditors-resolution-effects.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/CreditorsMeetingResolutionEffects.lean) · [映射分片](../../mapping/civil-commercial/bankruptcy-creditors-resolution-effects.md)

《企业破产法》第64条规定：债权人会议的决议，由出席会议的有表决权的债权人过半数通过，并且其所代表的债权额占无财产担保债权总额的二分之一以上。但是，本法另有规定的除外。债权人认为债权人会议的决议违反法律规定，损害其利益的，可以自债权人会议作出决议之日起十五日内，请求人民法院裁定撤销该决议，责令债权人会议依法重新作出决议。债权人会议的决议，对于全体债权人均有约束力。

## 法源与范围

- 《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）。
- 与既有 `Bankruptcy` 模块不重复。
- 未纳入：过半数、债权额比例、违法损害主张、十五日期限、撤销重新决议及约束力的具体认定；“本法另有规定的除外”例外不入模型。

## 模型核到的边界

- **第64条第1款**：出席有表决权债权人过半数通过 ∧ 所代表债权额占无财产担保债权总额二分之一以上。
- **第64条第2款**：认为决议违法损害利益 ∧ 十五日内请求撤销 ∧ 法院裁定撤销并责令重新决议。
- **第64条第3款**：债权人会议决议对全体债权人均有约束力。

## 算例与边界

- 三款分别建模，主模型为合取要件。

## 待法学复核的问题

1. **“本法另有规定的除外”**：例外情形范围。
2. **“损害其利益”**：撤销请求主体与审查标准。

## 范围与验证

- 模型证明的是第64条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.CreditorsMeetingResolutionEffects`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Bankruptcy/CreditorsMeetingResolutionEffects.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
