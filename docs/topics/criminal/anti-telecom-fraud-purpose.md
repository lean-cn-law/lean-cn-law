# 立法目的：反电信网络诈骗法第1条

[English](../../en/topics/criminal/anti-telecom-fraud-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Purpose.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-purpose.md)

《反电信网络诈骗法》第1条规定：为了预防、遏制和惩治电信网络诈骗活动，加强反电信网络诈骗工作，保护公民和组织的合法权益，维护社会稳定和国家安全，根据宪法，制定本法。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：各立法目的的具体内涵与衡量标准。

## 模型核到的边界

- **第1条**：预防遏制惩治天诈骗 ∧ 加强工作 ∧ 保护权益 ∧ 维护稳定和国家安全。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“社会稳定和国家安全”**：内涵。
2. **“预防、遏制和惩治”**：关系。
3. **“根据宪法”**：与宪法依据。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Purpose.lean --check-downstream`：生成 13 个候选（13 有效、0 无效），拦截 13/13，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
