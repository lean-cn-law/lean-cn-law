# 领馆及馆长使用派遣国国旗或者国徽：领事特权与豁免条例第3条

[English](../../en/topics/constitutional/consular-privileges-flag-emblem.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/FlagAndEmblem.lean) · [映射分片](../../mapping/constitutional/consular-privileges-flag-emblem.md)

《领事特权与豁免条例》第3条规定领馆及其馆长有权在领馆馆舍、馆长寓所和馆长执行职务所乘用的交通工具上使用派遣国国旗或者国徽。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 与既有 `ConsularPrivileges` 模块不重复。
- 未纳入：馆舍、寓所、交通工具及使用权能的具体认定。

## 模型核到的边界

- **第3条**：领馆及其馆长在馆舍、寓所和馆长执行职务所乘用交通工具上有权使用派遣国国旗或者国徽。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“馆长执行职务所乘用的交通工具”**：公务与私人使用界限。
2. **“使用派遣国国旗或者国徽”**：展示方式与限制。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.FlagAndEmblem`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/FlagAndEmblem.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
