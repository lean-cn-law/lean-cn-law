# 刑事责任年龄：刑法第17条的五款

[English](../../en/topics/criminal/criminal-age-of-criminal-responsibility.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AgeOfCriminalResponsibilityCrime.lean) · [映射分片](../../mapping/criminal/criminal-age-of-criminal-responsibility.md)

《刑法》第17条规定：已满十六周岁的人犯罪，应当负刑事责任。已满十四周岁不满十六周岁的人，犯故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪的，应当负刑事责任。已满十二周岁不满十四周岁的人，犯故意杀人、故意伤害罪，致人死亡或者以特别残忍手段致人重伤造成严重残疾，情节恶劣，经最高人民检察院核准追诉的，应当负刑事责任。对依照前三款规定追究刑事责任的不满十八周岁的人，应当从轻或者减轻处罚。因不满十六周岁不予刑事处罚的，责令其父母或者其他监护人加以管教；在必要的时候，依法进行专门矫治教育。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十七条。
- 与既有模块不重复。
- 未纳入：“故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪”“特别残忍手段”“严重残疾”“情节恶劣”“最高人民检察院核准追诉”“父母或者其他监护人”“必要的时候”的认定。

## 模型核到的边界

- **第一款（已满十六周岁）**：犯罪 ∧ 16 ≤ 年龄 → 应当负刑事责任。
- **第二款（已满十四不满十六）**：犯八类罪之一 ∧ 14 ≤ 年龄 < 16 → 应当负刑事责任。
- **第三款（已满十二不满十四）**：犯故意杀人、故意伤害罪 ∧ 致人死亡或者以特别残忍手段致人重伤造成严重残疾 ∧ 情节恶劣 ∧ 经最高人民检察院核准追诉 ∧ 12 ≤ 年龄 < 14 → 应当负刑事责任。
- **第四款（不满十八周岁）**：依照前三款规定追究刑事责任 ∧ 年龄 < 18 → 应当从轻或者减轻处罚。
- **第五款（责令管教/专门矫治教育）**：不予刑事处罚 ∧ 年龄 < 16 → 责令管教；∧ 在必要的时候 → 依法进行专门矫治教育。

## 算例与边界

- 年龄边界：15/16/17；13/14/15/16；11/12/13/14；17/18；15/16。

## 待法学复核的问题

1. **八类罪的界定**：盗窃、诈骗等是否包含（依司法解释）。
2. **“特别残忍手段”“严重残疾”“情节恶劣”**：认定标准。
3. **“经最高人民检察院核准追诉”**：程序。
4. **第四款“从轻或者减轻”的选择**：裁量标准。

## 范围与验证

- 模型证明的是第17条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AgeOfCriminalResponsibilityCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.AgeOfCriminalResponsibilityCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
