# 个人信息保护与涉诈信息重点保护、来源查证：反电信网络诈骗法第29条

[English](../../en/topics/criminal/anti-telecom-fraud-personal-info.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PersonalInfo.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-personal-info.md)

《反电信网络诈骗法》第29条规定：个人信息处理者应当依照《中华人民共和国个人信息保护法》等法律规定，规范个人信息处理，加强个人信息保护，建立个人信息被用于电信网络诈骗的防范机制。履行个人信息保护职责的部门、单位对可能被电信网络诈骗利用的物流信息、交易信息、贷款信息、医疗信息、婚介信息等实施重点保护。公安机关办理电信网络诈骗案件，应当同时查证犯罪所利用的个人信息来源，依法追究相关人员和单位责任。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“个人信息处理者”“个人信息保护法规定”“重点保护信息类型”的认定。

## 模型核到的边界

- **第29条第一款**：个人信息处理者 ∧ 规范处理 ∧ 加强保护 ∧ 建立防范机制。
- **第29条第二款第一句**：履职部门单位 ∧ 重点保护可能被利用的个人信息。
- **第29条第二款第二句**：公安机关办案 ∧ 查证信息来源 ∧ 依法追责。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“物流信息、交易信息、贷款信息、医疗信息、婚介信息等”**：范围。
2. **“防范机制”**：内容。
3. **“犯罪所利用的个人信息来源”**：查证要求。

## 范围与验证

- 模型证明的是第29条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PersonalInfo`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PersonalInfo.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
