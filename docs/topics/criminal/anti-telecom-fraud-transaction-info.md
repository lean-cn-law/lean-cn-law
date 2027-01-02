# 交易信息的完整准确传输与一致性：反电信网络诈骗法第19条

[English](../../en/topics/criminal/anti-telecom-fraud-transaction-info.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/TransactionInfo.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-transaction-info.md)

《反电信网络诈骗法》第19条规定：银行业金融机构、非银行支付机构应当按照国家有关规定，完整、准确传输直接提供商品或者服务的商户名称、收付款客户名称及账号等交易信息，保证交易信息的真实、完整和支付全流程中的一致性。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“国家有关规定”“交易信息”“支付全流程中的一致性”的认定。

## 模型核到的边界

- **第19条**：银行/非银行支付机构 ∧ 完整准确传输交易信息 ∧ 保证真实完整和全流程一致。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“支付全流程中的一致性”**：认定。
2. **“交易信息”**：范围。
3. **“国家有关规定”**：依据。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.TransactionInfo`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.TransactionInfo.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
