# 公安机关打击治理机制、队伍配合与立案侦查：反电信网络诈骗法第27条

[English](../../en/topics/criminal/anti-telecom-fraud-police-duties.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PoliceDuties.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-police-duties.md)

《反电信网络诈骗法》第27条规定：公安机关应当建立完善打击治理电信网络诈骗工作机制，加强专门队伍和专业技术建设，各警种、各地公安机关应当密切配合，依法有效惩处电信网络诈骗活动。公安机关接到电信网络诈骗活动的报案或者发现电信网络诈骗活动，应当依照《中华人民共和国刑事诉讼法》的规定立案侦查。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“专门队伍和专业技术建设”“各警种、各地公安机关”“刑事诉讼法规定的立案侦查”的认定。

## 模型核到的边界

- **第27条第一款**：公安机关 ∧ 工作机制 ∧ 队伍和技术建设 ∧ 各警种各地配合 ∧ 依法惩处。
- **第27条第二款**：接到报案或发现诈骗 ∧ 依照《刑事诉讼法》立案侦查。

## 算例与边界

- 五要件、二要件合取：任一要件否定 → 否定；有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“专门队伍和专业技术建设”**：标准。
2. **“各警种、各地公安机关密切配合”**：机制。
3. **“立案侦查”**：与《刑事诉讼法》衔接。

## 范围与验证

- 模型证明的是第27条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PoliceDuties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PoliceDuties.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
