# 政府有关部门及其工作人员滥用职权等的责任：红十字会法第28条

[English](../../en/topics/social/red-cross-supervision-abuse-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Social/RedCrossSociety/SupervisionAbuseLiability.lean) · [映射分片](../../mapping/social/red-cross-supervision-abuse-liability.md)

《红十字会法》第28条规定各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。

## 法源与范围

- 《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）。
- 分句建模，共用第28条完整引文；三类行为以析取刻画。
- 未纳入：主体、行为、处分与刑事责任的具体认定。

## 模型核到的边界

- **处分责任**：政府有关部门及其工作人员 ∧ （滥用职权 ∨ 玩忽职守 ∨ 徇私舞弊）∧ 依法给予处分。
- **刑事责任**：上述主体与行为 ∧ 构成犯罪 ∧ 依法追究刑事责任。

## 算例与边界

- 任一行为成立即可满足行为要件；主体、行为或后果否定时否定；部分未定时未定。

## 待法学复核的问题

1. **“滥用职权、玩忽职守、徇私舞弊”**：三类行为界定。
2. **“直接负责的主管人员和其他直接责任人员”**：责任主体认定。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/SupervisionAbuseLiability.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
