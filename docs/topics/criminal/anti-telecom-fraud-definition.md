# 电信网络诈骗的定义：反电信网络诈骗法第2条

[English](../../en/topics/criminal/anti-telecom-fraud-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Definition.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-definition.md)

《反电信网络诈骗法》第2条规定：本法所称电信网络诈骗，是指以非法占有为目的，利用电信网络技术手段，通过远程、非接触等方式，诈骗公私财物的行为。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud/AccountOpening`、`AntiTelecomFraud` 模块不重复。
- 未纳入：“非法占有为目的”“电信网络技术手段”“远程、非接触等方式”“诈骗公私财物”的认定。

## 模型核到的边界

- **第2条**：以非法占有为目的 ∧ 利用电信网络技术手段 ∧ 通过远程、非接触等方式 ∧ 诈骗公私财物。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“非法占有为目的”**：认定。
2. **“电信网络技术手段”**：范围。
3. **“远程、非接触等方式”**：界定。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Definition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Definition.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
