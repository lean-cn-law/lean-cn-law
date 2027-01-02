# 共同生活的配偶及未成年子女的特权与豁免：领事特权与豁免条例第21条

[English](../../en/topics/constitutional/consular-privileges-family-members.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/FamilyMembers.lean) · [映射分片](../../mapping/constitutional/consular-privileges-family-members.md)

《领事特权与豁免条例》第21条规定与领事官员、行政技术人员、服务人员共同生活的配偶及未成年子女分别享有对应人员依第7、17、18、19条所享有的特权与豁免，但身为中国公民或在中国永久居留的外国人除外。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 与既有 `ConsularPrivileges` 模块不重复。
- 未纳入：共同生活、未成年、除外身份及特权内容的具体认定。

## 模型核到的边界

- **领事官员家属**：共同生活的配偶及未成年子女 ∧ 非除外身份。
- **行政技术人员家属**：同。
- **服务人员家属**：同。

## 算例与边界

- 家属身份成立且不属于除外身份时成立；家属否定或属于除外身份时否定；家属成立且除外身份状态未定时未定。

## 待法学复核的问题

1. **“共同生活”**：认定标准。
2. **“身为中国公民或者在中国永久居留的外国人”**：范围与例外效果。
3. **“分别享有”**：四条规定特权豁免如何对应适用。

## 范围与验证

- 模型证明的是第21条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.FamilyMembers`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/FamilyMembers.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
