# 禁止为电信网络诈骗提供支持帮助与经营者监测处置义务：反电信网络诈骗法第25条

[English](../../en/topics/criminal/anti-telecom-fraud-support-help.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/SupportHelp.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-support-help.md)

《反电信网络诈骗法》第25条规定：任何单位和个人不得为他人实施电信网络诈骗活动提供下列支持或者帮助：（一）出售、提供个人信息；（二）帮助他人通过虚拟货币交易等方式洗钱；（三）其他为电信网络诈骗活动提供支持或者帮助的行为。电信业务经营者、互联网服务提供者应当依照国家有关规定，履行合理注意义务，对利用下列业务从事涉诈支持、帮助活动进行监测识别和处置：（一）提供互联网接入、服务器托管、网络存储、通讯传输、线路出租、域名解析等网络资源服务；（二）提供信息发布或者搜索、广告推广、引流推广等网络推广服务；（三）提供应用程序、网站等网络技术、产品的制作、维护服务；（四）提供支付结算服务。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：各类支持帮助行为和业务类别的具体认定。

## 模型核到的边界

- **第25条第一款**：任何单位和个人 ∧ 提供支持或帮助 ∧ 属于所列类别。
- **第25条第一款（一）至（三）**：三类择一。
- **第25条第二款**：电信/互联网经营者 ∧ 合理注意义务 ∧ 对所列业务中涉诈支持帮助活动监测识别处置 ∧ 业务属所列类别。
- **第25条第二款（一）至（四）**：四类业务择一。

## 算例与边界

- 禁止与义务为合取；类别范围为择一。

## 待法学复核的问题

1. **“虚拟货币交易等方式洗钱”**：范围。
2. **“合理注意义务”**：标准。
3. **“网络技术、产品的制作、维护服务”**：范围。

## 范围与验证

- 模型证明的是第25条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.SupportHelp`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.SupportHelp.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
