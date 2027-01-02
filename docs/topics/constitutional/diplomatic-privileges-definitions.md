# 用语含义：外交特权与豁免条例第28条

[English](../../en/topics/constitutional/diplomatic-privileges-definitions.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Definitions.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-definitions.md)

《外交特权与豁免条例》第28条界定使馆馆长、使馆人员、使馆工作人员、使馆外交人员、外交代表、使馆行政技术人员、使馆服务人员、私人服务员及使馆馆舍九项用语。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 与既有 `DiplomaticPrivileges` 模块不重复。
- 未纳入：各项身份、人员范围及馆舍构成的具体认定。

## 模型核到的边界

- **第28条**：九项用语含义均符合本条定义。

## 算例与边界

- 九项全部成立时成立；任一项否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“使馆外交人员”与“外交代表”**：两类概念的外延关系。
2. **“使馆馆舍”**：馆长官邸及附属土地范围。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Definitions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Definitions.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
