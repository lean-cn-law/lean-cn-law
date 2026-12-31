# 外交代表机构与外国官员特权豁免的保留：外国国家豁免法第20条

[English](../../en/topics/constitutional/foreign-state-immunity-diplomatic-savings.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Immunity/DiplomaticAndStateOfficialImmunitySavings.lean) · [映射分片](../../mapping/constitutional/foreign-state-immunity-diplomatic-savings.md)

《外国国家豁免法》第20条规定：本法规定不影响外国的外交代表机构、领事机构、特别使团、驻国际组织代表团、派往国际会议的代表团及上述机构的相关人员根据中华人民共和国的法律、中华人民共和国缔结或者参加的国际条约享有的特权与豁免。本法规定不影响外国国家元首、政府首脑、外交部长及其他具有同等身份的官员根据中华人民共和国的法律、中华人民共和国缔结或者参加的国际条约以及国际习惯享有的特权与豁免。

## 法源与范围

- 《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）。
- 与既有 `Immunity` 模块不重复。
- 未纳入：机构与人员范围、特权豁免依据及“不受本法影响”的具体认定。

## 模型核到的边界

- **第20条第1款**：外国使领团等机构及人员 ∧ 根据中国法律和国际条约享有的特权与豁免不受本法影响。
- **第20条第2款**：外国国家元首等官员 ∧ 根据中国法律、国际条约及国际习惯享有的特权与豁免不受本法影响。

## 算例与边界

- 两款分别建模，均为两要件合取。

## 待法学复核的问题

1. **“具有同等身份的官员”**：范围认定。
2. **“国际习惯”**：习惯法内容的证明。

## 范围与验证

- 模型证明的是第20条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Immunity/DiplomaticAndStateOfficialImmunitySavings.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
