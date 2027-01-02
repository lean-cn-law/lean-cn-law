# Phone card limits, abnormal applications and verification mechanisms: Anti-Telecom Fraud Law Art. 10

[中文](../../../topics/criminal/anti-telecom-fraud-phone-card-limits.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PhoneCardLimits.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-phone-card-limits.md)

Article 10 of the Anti-Telecom and Online Fraud Law provides: 办理电话卡不得超出国家有关规定限制的数量。对经识别存在异常办卡情形的，电信业务经营者有权加强核查或者拒绝办卡。具体识别办法由国务院电信主管部门制定。国务院电信主管部门组织建立电话用户开卡数量核验机制和风险信息共享机制，并为用户查询名下电话卡信息提供便捷渠道。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “quantity limit under State regulations”, “abnormal card application”, “specific identification measures” and “verification and risk sharing mechanisms”.

## Boundaries proved by the model

- **Article 10 para. 1**: not exceeding quantity limit → satisfied; exceeding → not satisfied.
- **Article 10 para. 2**: telecom operator ∧ abnormal application ∧ strengthens verification or refuses.
- **Article 10 para. 3**: State Council telecom authority ∧ establishes two mechanisms ∧ convenient query channel.

## Examples and boundaries

- Para. 1 is a negative-element model; paras. 2 and 3 are conjunctions.

## Questions for legal review

1. **“Quantity limit under State regulations”**: specific basis.
2. **“Abnormal card application”**: identification measures.
3. **“Convenient channel”**: form.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 10 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PhoneCardLimits` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PhoneCardLimits.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
