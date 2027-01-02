# 体育仲裁特别程序：体育法第100条

[English](../../en/topics/administrative/sports-special-arbitration-procedure.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SpecialArbitrationProcedure.lean) · [映射分片](../../mapping/administrative/sports-special-arbitration-procedure.md)

《体育法》第100条规定：需要即时处理的体育赛事活动纠纷，适用体育仲裁特别程序。特别程序由体育仲裁规则规定。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：即时处理纠纷与特别程序的具体认定。

## 模型核到的边界

- **第100条**：需要即时处理的体育赛事活动纠纷适用体育仲裁特别程序 ∧ 特别程序由体育仲裁规则规定。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“需要即时处理”**：紧急情形认定。
2. **“特别程序”**：程序内容与时限。

## 范围与验证

- 模型证明的是第100条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SpecialArbitrationProcedure`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SpecialArbitrationProcedure.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
