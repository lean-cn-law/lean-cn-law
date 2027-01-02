# 领事官员不得为私人利益从事职务范围以外职业或商业活动：领事特权与豁免条例第25条

[English](../../en/topics/constitutional/consular-privileges-private-occupation-prohibition.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/PrivateOccupationProhibition.lean) · [映射分片](../../mapping/constitutional/consular-privileges-private-occupation-prohibition.md)

《领事特权与豁免条例》第25条规定领事官员不得在中国境内为私人利益从事任何职务范围以外的职业或者商业活动。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 与既有 `ConsularPrivileges` 模块不重复。
- 未纳入：领事官员身份、职务范围及职业商业活动的具体认定。

## 模型核到的边界

- **第25条**：领事官员不得在中国境内为私人利益从事任何职务范围以外的职业或者商业活动。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“职务范围以外”**：职务范围界定。
2. **“为私人利益”**：利益归属判断。

## 范围与验证

- 模型证明的是第25条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.PrivateOccupationProhibition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/PrivateOccupationProhibition.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
