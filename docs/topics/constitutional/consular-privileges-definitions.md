# 用语含义：领事特权与豁免条例第28条

[English](../../en/topics/constitutional/consular-privileges-definitions.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/Definitions.lean) · [映射分片](../../mapping/constitutional/consular-privileges-definitions.md)

《领事特权与豁免条例》第28条界定领馆、领区、领馆馆长、领事官员、领馆行政技术人员、领馆服务人员、领馆成员、私人服务人员及领馆馆舍九项用语。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 与既有 `ConsularPrivileges` 模块不重复。
- 未纳入：领馆类别、领区、人员范围及馆舍构成的具体认定。

## 模型核到的边界

- **第28条**：九项用语含义均符合本条定义。

## 算例与边界

- 九项全部成立时成立；任一项否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“领馆馆长”与“领事官员”**：两类概念外延关系。
2. **“专供领馆使用的建筑物”**：馆舍界定。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.Definitions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/Definitions.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
