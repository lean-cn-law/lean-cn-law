# 军人违反职责罪的定义：刑法第420条的三要件

[English](../../en/topics/criminal/criminal-military-duty-violation-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryDutyViolationDefinitionCrime.lean) · [映射分片](../../mapping/criminal/criminal-military-duty-violation-definition.md)

《刑法》第420条规定：军人违反职责，危害国家军事利益，依照法律应当受刑罚处罚的行为，是军人违反职责罪。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百二十条。
- 与既有模块不重复。
- 未纳入：“军人”“违反职责”“危害国家军事利益”“依照法律应当受刑罚处罚”的认定，本章各具体犯罪（第421条至第451条）的构成要件。

## 模型核到的边界

- **第420条（军人违反职责罪的定义）**：军人违反职责 ∧ 危害国家军事利益 ∧ 依照法律应当受刑罚处罚 → 是军人违反职责罪。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“军人”**：适用范围（含预备役人员等）。
2. **“违反职责”**：职责来源与范围。
3. **“危害国家军事利益”**：认定标准。
4. **与本章各具体犯罪的衔接**：留待法学复核。

## 范围与验证

- 模型证明的是第420条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryDutyViolationDefinitionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryDutyViolationDefinitionCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
