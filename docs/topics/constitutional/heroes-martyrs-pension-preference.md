# 英雄烈士抚恤优待制度与定期走访慰问：英雄烈士保护法第21条

[English](../../en/topics/constitutional/heroes-martyrs-pension-preference.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/PensionAndPreferentialTreatment.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-pension-preference.md)

《英雄烈士保护法》第21条规定抚恤优待制度、遗属各类优待及定期走访慰问。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：抚恤优待制度、遗属各类优待、水平适应提高及走访慰问的具体认定。

## 模型核到的边界

- **第1款**：实行制度 ∧ 遗属享受教育就业养老住房医疗等优待 ∧ 水平适应逐步提高。
- **第2款**：关心生活情况 ∧ 每年定期走访慰问。

## 算例与边界

- 第1款三项合取；第2款两要件合取；按三值语义传播。

## 待法学复核的问题

1. **“逐步提高”**：提高机制与标准。
2. **“每年定期走访慰问”**：频次与形式。

## 范围与验证

- 模型证明的是第21条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.PensionAndPreferentialTreatment`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/PensionAndPreferentialTreatment.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
