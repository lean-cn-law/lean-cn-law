# 行使权利的条件与界限：集会游行示威法第4条

[English](../../en/topics/constitutional/assembly-rights-conditions-limits.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/RightsConditionsAndLimits.lean) · [映射分片](../../mapping/constitutional/assembly-rights-conditions-limits.md)

《集会游行示威法》第4条规定公民行使集会、游行、示威权利时必须遵守宪法和法律，不得反对宪法所确定的基本原则，不得损害国家的、社会的、集体的利益和其他公民的合法的自由和权利。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 与既有 `Assembly` 模块不重复。
- 未纳入：守法、反对基本原则及损害利益的具体认定。

## 模型核到的边界

- **第4条**：行使权利 ∧ 遵守宪法和法律 ∧ 不反对宪法基本原则 ∧ 不损害国家、社会、集体利益和其他公民合法自由和权利。

## 算例与边界

- 四要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“宪法所确定的基本原则”**：具体内容与认定。
2. **“国家的、社会的、集体的利益”**：与公共秩序的区分。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.RightsConditionsAndLimits`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/RightsConditionsAndLimits.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
