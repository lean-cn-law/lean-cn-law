# 异常账户和可疑交易监测、跨机构统一监测系统与信息使用限制：反电信网络诈骗法第18条

[English](../../en/topics/criminal/anti-telecom-fraud-bank-monitoring.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/BankMonitoring.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-bank-monitoring.md)

《反电信网络诈骗法》第18条规定：银行业金融机构、非银行支付机构应当对银行账户、支付账户及支付结算服务加强监测，建立完善符合电信网络诈骗活动特征的异常账户和可疑交易监测机制。中国人民银行统筹建立跨银行业金融机构、非银行支付机构的反洗钱统一监测系统，会同国务院公安部门完善与电信网络诈骗犯罪资金流转特点相适应的反洗钱可疑交易报告制度。对监测识别的异常账户和可疑交易，银行业金融机构、非银行支付机构应当根据风险情况，采取核实交易情况、重新核验身份、延迟支付结算、限制或者中止有关业务等必要的防范措施。银行业金融机构、非银行支付机构依照第一款规定开展异常账户和可疑交易监测时，可以收集异常客户互联网协议地址、网卡地址、支付受理终端信息等必要的交易信息、设备位置信息。上述信息未经客户授权，不得用于反电信网络诈骗以外的其他用途。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：各项监测、防范措施及信息类型的认定。

## 模型核到的边界

- **第18条第一款**：银行/非银行支付机构 ∧ 加强监测 ∧ 建立完善监测机制。
- **第18条第二款**：人民银行统筹 ∧ 跨机构统一监测系统 ∧ 完善可疑交易报告制度。
- **第18条第三款**：银行/非银行支付机构 ∧ 识别异常和可疑交易 ∧ 按风险采取必要防范措施。
- **第18条第四款**：银行/非银行支付机构 ∧ 依第一款收集必要信息 ∧ 未经授权不得用于其他用途。

## 算例与边界

- 各款三要件合取。

## 待法学复核的问题

1. **“异常账户和可疑交易监测机制”**：标准。
2. **“必要的防范措施”**：形式与比例。
3. **“必要的交易信息、设备位置信息”**：范围。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
