# Re-verification of suspected abnormal phone card users and function restriction: Anti-Telecom Fraud Law Art. 11

[中文](../../../topics/criminal/anti-telecom-fraud-reverification.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Reverification.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-reverification.md)

Article 11 of the Anti-Telecom and Online Fraud Law provides: 电信业务经营者对监测识别的涉诈异常电话卡用户应当重新进行实名核验，根据风险等级采取有区别的、相应的核验措施。对未按规定核验或者核验未通过的，电信业务经营者可以限制、暂停有关电话卡功能。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “suspected fraud abnormal users”, “risk level” and “verification measures”.

## Boundaries proved by the model

- **Article 11 sentence 1**: telecom operator ∧ abnormal users ∧ re-verification ∧ differentiated measures by risk level.
- **Article 11 sentence 2**: not verified or failed verification ∧ restricts/suspends card functions.

## Examples and boundaries

- Four-way and two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Risk level”**: classification.
2. **“Differentiated and corresponding measures”**: content.
3. **“Verification failed”**: assessment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 11 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Reverification` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Reverification.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
