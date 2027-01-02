# 涉诈异常电话卡用户重新实名核验与功能限制：反电信网络诈骗法第11条

[English](../../en/topics/criminal/anti-telecom-fraud-reverification.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Reverification.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-reverification.md)

《反电信网络诈骗法》第11条规定：电信业务经营者对监测识别的涉诈异常电话卡用户应当重新进行实名核验，根据风险等级采取有区别的、相应的核验措施。对未按规定核验或者核验未通过的，电信业务经营者可以限制、暂停有关电话卡功能。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“涉诈异常电话卡用户”“风险等级”“核验措施”的认定。

## 模型核到的边界

- **第11条第一句**：电信业务经营者 ∧ 涉诈异常用户 ∧ 重新实名核验 ∧ 按风险等级采取有区别措施。
- **第11条第二句**：未按规定核验或核验未通过 ∧ 限制、暂停电话卡功能。

## 算例与边界

- 四要件、二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“风险等级”**：划分。
2. **“有区别的、相应的核验措施”**：内容。
3. **“核验未通过”**：认定。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Reverification`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Reverification.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
