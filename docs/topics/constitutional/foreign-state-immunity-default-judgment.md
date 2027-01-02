# 缺席判决与上诉期限：外国国家豁免法第18条

[English](../../en/topics/constitutional/foreign-state-immunity-default-judgment.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Immunity/DefaultJudgmentAndAppeal.lean) · [映射分片](../../mapping/constitutional/foreign-state-immunity-default-judgment.md)

《外国国家豁免法》第18条规定：经送达完成，外国国家未在中华人民共和国的法院指定期限内出庭的，法院应当主动查明该外国国家是否享有管辖豁免。对于外国国家在中华人民共和国的法院不享有管辖豁免的案件，法院可以缺席判决，但应当在诉讼文书送达之日的六个月以后。中华人民共和国的法院对外国国家作出的缺席判决，应当按照本法第十七条的规定送达。外国国家对中华人民共和国的法院缺席判决提起上诉的期限为六个月，从判决书送达之日起计算。

## 法源与范围

- 《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）。
- 与既有 `Immunity` 模块不重复。
- 未纳入：送达、出庭、豁免查明、缺席判决条件与上诉期限的具体认定。

## 模型核到的边界

- **第18条第1款**：送达完成 ∧ 未指定期限出庭 ∧ 主动查明豁免 ∧ 不享有豁免 ∧ 可以缺席判决 ∧ 送达之日六个月以后（days≥6）。
- **第18条第2款**：作出缺席判决 ∧ 按照第17条规定送达。
- **第18条第3款**：外国国家对缺席判决提起上诉 ∧ 自判决书送达之日起六个月内（months≤6）。

## 算例与边界

- 六个月边界：第1款 months=6 成立、5 否定；第3款 months=6 成立、7 否定。

## 待法学复核的问题

1. **“指定期限”**：法院指定出庭期限的确定。
2. **“六个月以后”**：起算日与期间计算规则。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Immunity/DefaultJudgmentAndAppeal.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
