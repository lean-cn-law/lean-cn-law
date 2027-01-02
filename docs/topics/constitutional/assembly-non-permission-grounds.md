# 不予许可的情形：集会游行示威法第12条

[English](../../en/topics/constitutional/assembly-non-permission-grounds.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/NonPermissionGrounds.lean) · [映射分片](../../mapping/constitutional/assembly-non-permission-grounds.md)

《集会游行示威法》第12条列举申请举行的集会、游行、示威不予许可的四项情形：反对宪法基本原则、危害国家统一主权和领土完整、煽动民族分裂、有充分根据认定将直接危害公共安全或严重破坏社会秩序。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 与既有 `Assembly` 模块不重复。
- 未纳入：申请行为及四项情形是否成立的具体认定。

## 模型核到的边界

- **第12条**：申请举行集会、游行、示威 ∧ 四项情形之一 → 不予许可。

## 算例与边界

- 申请成立时：四项情形至少一项成立 → 成立；四项情形均否定 → 否定；四项情形均未成立且部分情形未定时未定；未申请 → 否定。

## 待法学复核的问题

1. **第(四)项“有充分根据认定”**：判断主体与证明标准。
2. **第(一)(二)(三)项**：构成要件的具体认定。

## 范围与验证

- 模型证明的是第12条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.NonPermissionGrounds`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/NonPermissionGrounds.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
