# 证据调取技术支持协助、涉诈线索移送与反馈机制：反电信网络诈骗法第26条

[English](../../en/topics/criminal/anti-telecom-fraud-clue-transfer.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/ClueTransfer.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-clue-transfer.md)

《反电信网络诈骗法》第26条规定：公安机关办理电信网络诈骗案件依法调取证据的，互联网服务提供者应当及时提供技术支持和协助。互联网服务提供者依照本法规定对有关涉诈信息、活动进行监测时，发现涉诈违法犯罪线索、风险信息的，应当依照国家有关规定，根据涉诈风险类型、程度情况移送公安、金融、电信、网信等部门。有关部门应当建立完善反馈机制，将相关情况及时告知移送单位。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“依法调取证据”“涉诈违法犯罪线索、风险信息”“涉诈风险类型、程度情况”的认定。

## 模型核到的边界

- **第26条第一款**：公安机关依法调取证据 ∧ 互联网服务提供者及时提供技术支持和协助。
- **第26条第二款第一句**：监测涉诈信息活动 ∧ 发现线索风险信息 ∧ 按风险类型程度移送。
- **第26条第二款第二句**：有关部门 ∧ 建立完善反馈机制 ∧ 及时告知移送单位。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“涉诈风险类型、程度情况”**：分类标准。
2. **“技术支持和协助”**：范围。
3. **“及时告知”**：时限。

## 范围与验证

- 模型证明的是第26条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.ClueTransfer`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.ClueTransfer.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
