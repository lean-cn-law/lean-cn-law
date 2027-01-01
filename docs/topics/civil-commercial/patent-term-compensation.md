# 专利权期限与期限补偿：专利法第42条

[English](../../en/topics/civil-commercial/patent-term-compensation.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentTermAndCompensation.lean) · [映射分片](../../mapping/civil-commercial/patent-term-compensation.md)

《专利法》第42条分三款规定三类专利期限（20/10/15 年）、授权延迟补偿（4/3 年门槛）及新药专利补偿（补偿≤5 年、总有效期限≤14 年）。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `PatentTerm` 等模块不重复。
- 未纳入：申请日、实质审查请求日、上市许可及延迟成因的具体认定。

## 模型核到的边界

- **第42条第1款（发明）**：自申请日起计算 ∧ 期限年数 = 20。
- **第42条第1款（实用新型）**：自申请日起计算 ∧ 期限年数 = 10。
- **第42条第1款（外观设计）**：自申请日起计算 ∧ 期限年数 = 15。
- **第42条第2款**：申请日满 4 年 ∧ 实审请求日满 3 年 ∧ 专利权人请求 ∧ 存在不合理延迟 ∧ 非申请人引起时，给予期限补偿。
- **第42条第3款**：新药在华获上市许可 ∧ 专利权人请求时，给予补偿 ∧ 补偿期限 ≤ 5 年 ∧ 批准上市后总有效专利权期限 ≤ 14 年。

## 算例与边界

- 第1款：19/20/21（发明）、9/10/11（实用新型）、14/15/16（外观设计）分别验证临界值。
- 第2款：4/3 成立、3/3 不触发、4/2 不触发；申请人引起、无不合理延迟不触发；4/3 且所有要件成立但未补偿时否定。
- 第3款：补偿 5 年且总有效 14 年成立；补偿 6 年或总有效 15 年否定；未获上市许可或未请求不触发。

## 待法学复核的问题

1. **第1款“二十年/十年/十五年”**：起算日是否包含申请日，期限届满日遇节假日是否顺延。
2. **第2款“不合理延迟”**：判断标准与实质审查程序中止等期间是否扣除。
3. **第3款“新药”**：范围与药品上市许可持有人、专利期限补偿制度衔接。

## 范围与验证

- 模型证明的是第42条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTermAndCompensation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentTermAndCompensation.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
