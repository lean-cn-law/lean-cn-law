# 社会力量参与英雄烈士保护与捐赠税收优惠：英雄烈士保护法第20条

[English](../../en/topics/constitutional/heroes-martyrs-social-participation-tax.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/SocialParticipationAndTaxPreference.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-social-participation-tax.md)

《英雄烈士保护法》第20条规定社会力量参与保护及捐赠税收优惠。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：公益活动方式、参与保护、捐赠及税收优惠的具体认定。

## 模型核到的边界

- **第1款**：鼓励支持公益活动方式参与 ∧ 参与英雄烈士保护工作。
- **第2款**：未捐赠用于保护 ∨ 依法享受税收优惠。

## 算例与边界

- 第1款两要件合取；第2款条件式：条件否定时成立，条件成立且优惠时成立，条件成立未优惠时否定，条件未定未优惠时未定。

## 待法学复核的问题

1. **“等公益活动的方式”**：活动范围。
2. **“依法享受税收优惠”**：税法依据与优惠比例。

## 范围与验证

- 模型证明的是第20条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.SocialParticipationAndTaxPreference`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/SocialParticipationAndTaxPreference.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
