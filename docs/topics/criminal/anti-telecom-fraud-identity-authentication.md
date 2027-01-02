# 国家网络身份认证公共服务建设与涉诈异常账号重新核验：反电信网络诈骗法第33条

[English](../../en/topics/criminal/anti-telecom-fraud-identity-authentication.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/IdentityAuthentication.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-identity-authentication.md)

《反电信网络诈骗法》第33条规定：国家推进网络身份认证公共服务建设，支持个人、企业自愿使用，电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者对存在涉诈异常的电话卡、银行账户、支付账户、互联网账号，可以通过国家网络身份认证公共服务对用户身份重新进行核验。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：公共服务、自愿使用、涉诈异常卡账户账号的认定。

## 模型核到的边界

- **第33条第一句**：国家推进公共服务建设 ∧ 支持自愿使用。
- **第33条第二句**：所列经营者/机构 ∧ 涉诈异常卡账户账号 ∧ 通过国家服务重新核验。

## 算例与边界

- 二要件、三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“国家网络身份认证公共服务”**：内容。
2. **“自愿使用”**：范围。
3. **“重新核验”**：程序。

## 范围与验证

- 模型证明的是第33条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IdentityAuthentication`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IdentityAuthentication.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
