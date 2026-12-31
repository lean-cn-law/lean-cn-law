# 互联网服务真实身份信息要求与不得提供服务：反电信网络诈骗法第21条

[English](../../en/topics/criminal/anti-telecom-fraud-internet-identity.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/InternetIdentity.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-internet-identity.md)

《反电信网络诈骗法》第21条规定：电信业务经营者、互联网服务提供者为用户提供下列服务，在与用户签订协议或者确认提供服务时，应当依法要求用户提供真实身份信息，用户不提供真实身份信息的，不得提供服务：（一）提供互联网接入服务；（二）提供网络代理等网络地址转换服务；（三）提供互联网域名注册、服务器托管、空间租用、云服务、内容分发服务；（四）提供信息、软件发布服务，或者提供即时通讯、网络交易、网络游戏、网络直播发布、广告推广服务。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：四类服务的具体认定。

## 模型核到的边界

- **第21条第一款**：电信业务经营者/互联网服务提供者 ∧ 提供所列服务 ∧ 签订或确认时要求真实身份信息。
- **第21条第一款第二句**：用户不提供真实身份信息 ∧ 不得提供服务。
- **第21条（一）至（四）**：四类服务择一。

## 算例与边界

- 要求与禁止为合取；服务范围择一。

## 待法学复核的问题

1. **“网络代理等网络地址转换服务”**：范围。
2. **“信息、软件发布服务”**：范围。
3. **“真实身份信息”**：内容。

## 范围与验证

- 模型证明的是第21条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetIdentity`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternetIdentity.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
