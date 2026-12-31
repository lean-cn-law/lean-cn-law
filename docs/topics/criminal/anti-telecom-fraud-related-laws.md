# 相关法律的适用：反电信网络诈骗法第49条

[English](../../en/topics/criminal/anti-telecom-fraud-related-laws.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/RelatedLaws.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-related-laws.md)

《反电信网络诈骗法》第49条规定：反电信网络诈骗工作涉及的有关管理和责任制度，本法没有规定的，适用《中华人民共和国网络安全法》、《中华人民共和国个人信息保护法》、《中华人民共和国反洗钱法》等相关法律规定。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：管理和责任制度范围、本法是否规定、相关法律具体内容。

## 模型核到的边界

- **第49条**：涉及管理和责任制度 ∧ 本法没有规定 ∧ 适用相关法律规定。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“本法没有规定”**：与本法其他条款的衔接。
2. **“等相关法律规定”**：其所指范围。

## 范围与验证

- 模型证明的是第49条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
