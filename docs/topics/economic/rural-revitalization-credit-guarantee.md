# 财政金融政策与农业信贷担保：乡村振兴促进法第63条

[English](../../en/topics/economic/rural-revitalization-credit-guarantee.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/CreditGuarantee.lean) · [映射分片](../../mapping/economic/rural-revitalization-credit-guarantee.md)

《乡村振兴促进法》第63条分两款规定的财政金融支持政策、融资担保机制以及农业信贷担保机构服务对象。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：各项任务落实以及“主要”“与农业生产直接相关”“等政策措施”的具体认定。

## 模型核到的边界

- **第63条第1款**：综合运用财政、金融等政策措施 ∧ 完善政府性融资担保机制 ∧ 依法完善乡村资产抵押担保权能 ∧ 改进乡村振兴金融支持和服务 ∧ 加强乡村振兴金融支持和服务。
- **第63条第2款**：主要为从事农业生产的经营主体服务 ∧ 主要为与农业生产直接相关的经营主体服务。

## 算例与边界

- 第1款五项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款两项均主要服务时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“等政策措施”**：是否包括土地、产业等非财政金融措施。
2. **第2款“主要”**：比例标准是否达到半数或更高。
3. **第2款“与农业生产直接相关”**：是否包括农资供应、加工流通等上下游主体。

## 范围与验证

- 模型证明的是第63条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.CreditGuarantee`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/CreditGuarantee.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
