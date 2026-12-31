# 非法设备、软件的禁止与识别阻断报告：反电信网络诈骗法第14条

[English](../../en/topics/criminal/anti-telecom-fraud-illegal-devices.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/IllegalDevices.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-illegal-devices.md)

《反电信网络诈骗法》第14条规定：任何单位和个人不得非法制造、买卖、提供或者使用下列设备、软件：（一）电话卡批量插入设备；（二）具有改变主叫号码、虚拟拨号、互联网电话违规接入公用电信网络等功能的设备、软件；（三）批量账号、网络地址自动切换系统，批量接收提供短信验证、语音验证的平台；（四）其他用于实施电信网络诈骗等违法犯罪的设备、软件。电信业务经营者、互联网服务提供者应当采取技术措施，及时识别、阻断前款规定的非法设备、软件接入网络，并向公安机关和相关行业主管部门报告。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：四类设备、软件的具体认定。

## 模型核到的边界

- **第14条第一款**：任何单位和个人 ∧ 非法制造买卖提供使用 ∧ 属于所列设备软件。
- **第14条第一款（一）至（四）**：四类择一。
- **第14条第二款**：电信业务经营者/互联网服务提供者 ∧ 技术措施识别阻断 ∧ 向公安机关和相关行业主管部门报告。

## 算例与边界

- 第一款与第二款合取；四类范围择一。

## 待法学复核的问题

1. **“批量插入设备”**：范围。
2. **“虚拟拨号、互联网电话违规接入”**：认定。
3. **“批量接收提供短信验证、语音验证的平台”**：范围。

## 范围与验证

- 模型证明的是第14条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IllegalDevices`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IllegalDevices.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
