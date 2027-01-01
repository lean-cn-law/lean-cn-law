# 适用范围、定义与排除：集会游行示威法第2条

[English](../../en/topics/constitutional/assembly-scope-definitions.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/ScopeAndDefinitions.lean) · [映射分片](../../mapping/constitutional/assembly-scope-definitions.md)

《集会游行示威法》第2条规定本法适用地域、集会、游行、示威的定义及不适用本法的三类活动。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 分五款建模，彼此不重复。
- 未纳入：各项活动性质及“正常”“传统”等具体认定。

## 模型核到的边界

- **第2条第1款**：在中华人民共和国境内 ∧ 举行集会、游行、示威。
- **第2条第2款**：聚集于露天公共场所 ∧ 发表意见、表达意愿。
- **第2条第3款**：在公共道路、露天公共场所列队行进 ∧ 表达共同意愿。
- **第2条第4款**：在露天公共场所或者公共道路上以集会、游行、静坐等方式 ∧ 表达要求、抗议或者支持、声援等共同意愿。
- **第2条第5款**：文娱体育活动、正常宗教活动、传统民间习俗活动之一 → 不适用本法。

## 算例与边界

- 第1至4款为两要件合取；第5款为三选一析取，均不成立时否定。

## 待法学复核的问题

1. **“露天公共场所”“公共道路”**：场所范围。
2. **“正常的宗教活动”“传统的民间习俗活动”**：认定标准。
3. **示威行为方式**：静坐等方式的边界。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.ScopeAndDefinitions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ScopeAndDefinitions.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
