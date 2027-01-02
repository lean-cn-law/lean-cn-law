# 物联网卡风险评估、登记、转售信息传送与监测处置：反电信网络诈骗法第12条

[English](../../en/topics/criminal/anti-telecom-fraud-iot-cards.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/IoTCards.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-iot-cards.md)

《反电信网络诈骗法》第12条规定：电信业务经营者建立物联网卡用户风险评估制度，评估未通过的，不得向其销售物联网卡；严格登记物联网卡用户身份信息；采取有效技术措施限定物联网卡开通功能、使用场景和适用设备。单位用户从电信业务经营者购买物联网卡再将载有物联网卡的设备销售给其他用户的，应当核验和登记用户身份信息，并将销量、存量及用户实名信息传送给号码归属的电信业务经营者。电信业务经营者对物联网卡的使用建立监测预警机制。对存在异常使用情形的，应当采取暂停服务、重新核验身份和使用场景或者其他合同约定的处置措施。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“风险评估制度”“有效技术措施”“异常使用情形”“合同约定的处置措施”的认定。

## 模型核到的边界

- **第12条第一款**：电信业务经营者 ∧ 风险评估与登记控制五要件。
- **第12条第二款**：单位用户转售涉物联网卡设备四要件。
- **第12条第三款**：监测预警与异常处置四要件。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“风险评估制度”**：内容。
2. **“异常使用情形”**：认定。
3. **“合同约定的处置措施”**：范围。

## 范围与验证

- 模型证明的是第12条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IoTCards`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IoTCards.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
