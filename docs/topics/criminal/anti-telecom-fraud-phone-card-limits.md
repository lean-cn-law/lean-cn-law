# 电话卡数量限制、异常办卡核查与核验机制：反电信网络诈骗法第10条

[English](../../en/topics/criminal/anti-telecom-fraud-phone-card-limits.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PhoneCardLimits.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-phone-card-limits.md)

《反电信网络诈骗法》第10条规定：办理电话卡不得超出国家有关规定限制的数量。对经识别存在异常办卡情形的，电信业务经营者有权加强核查或者拒绝办卡。具体识别办法由国务院电信主管部门制定。国务院电信主管部门组织建立电话用户开卡数量核验机制和风险信息共享机制，并为用户查询名下电话卡信息提供便捷渠道。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“国家有关规定限制的数量”“异常办卡情形”“具体识别办法”“核验机制和风险信息共享机制”的认定。

## 模型核到的边界

- **第10条第一款**：未超数量限制 → 符合；超出 → 不符合。
- **第10条第二款**：电信业务经营者 ∧ 异常办卡情形 ∧ 加强核查或拒绝办卡。
- **第10条第三款**：国务院电信主管部门 ∧ 组织建立两机制 ∧ 提供便捷查询渠道。

## 算例与边界

- 第一款为否定要件；第二、三款为合取。

## 待法学复核的问题

1. **“国家有关规定限制的数量”**：具体依据。
2. **“异常办卡情形”**：识别办法。
3. **“便捷渠道”**：形式。

## 范围与验证

- 模型证明的是第10条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PhoneCardLimits`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PhoneCardLimits.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
