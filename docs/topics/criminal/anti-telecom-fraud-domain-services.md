# 域名解析、跳转、链接转换服务核验与日志留存追溯：反电信网络诈骗法第24条

[English](../../en/topics/criminal/anti-telecom-fraud-domain-services.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/DomainServices.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-domain-services.md)

《反电信网络诈骗法》第24条规定：提供域名解析、域名跳转、网址链接转换服务的，应当按照国家有关规定，核验域名注册、解析信息和互联网协议地址的真实性、准确性，规范域名跳转，记录并留存所提供相应服务的日志信息，支持实现对解析、跳转、转换记录的溯源。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“域名解析、跳转、链接转换服务”“国家有关规定”“日志信息”“溯源”的认定。

## 模型核到的边界

- **第24条**：提供域名服务 ∧ 核验真实准确 ∧ 规范域名跳转 ∧ 记录留存日志 ∧ 支持溯源。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“网址链接转换服务”**：范围。
2. **“日志信息”**：留存期限与内容。
3. **“溯源”**：要求。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.DomainServices`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.DomainServices.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
