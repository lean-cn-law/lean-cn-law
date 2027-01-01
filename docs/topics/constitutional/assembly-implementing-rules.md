# 实施条例与实施办法的制定：集会游行示威法第35条

[English](../../en/topics/constitutional/assembly-implementing-rules.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/ImplementingRules.lean) · [映射分片](../../mapping/constitutional/assembly-implementing-rules.md)

《集会游行示威法》第35条规定国务院公安部门可以制定实施条例报国务院批准施行，省级人大常委会可以制定实施办法。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 分款建模，彼此不重复。
- 未纳入：制定与批准及实施办法的具体认定；“可以制定”为裁量性规范。

## 模型核到的边界

- **第35条第1款**：国务院公安部门制定实施条例 ∧ 报国务院批准施行。
- **第35条第2款**：省、自治区、直辖市人大常委会制定实施办法。

## 算例与边界

- 第1款两要件合取；第2款单一要件；全部成立时成立，任一否定时否定。

## 待法学复核的问题

1. **“国务院公安部门”**：现行部门名称对应。
2. **“报国务院批准施行”**：批准程序与公布形式。

## 范围与验证

- 模型证明的是第35条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.ImplementingRules`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ImplementingRules.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
