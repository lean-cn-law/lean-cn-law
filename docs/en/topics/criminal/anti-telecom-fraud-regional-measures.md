# Temporary risk prevention measures in specific regions: Anti-Telecom Fraud Law Art. 35

[中文](../../../topics/criminal/anti-telecom-fraud-regional-measures.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/RegionalMeasures.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-regional-measures.md)

Article 35 of the Anti-Telecom and Online Fraud Law provides: 经国务院反电信网络诈骗工作机制决定或者批准，公安、金融、电信等部门对电信网络诈骗活动严重的特定地区，可以依照国家有关规定采取必要的临时风险防范措施。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “working mechanism”, “specific regions” and “temporary risk prevention measures”.

## Boundaries proved by the model

- **Article 35**: decision or approval ∧ relevant departments ∧ specific region ∧ temporary measures under State regulations.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Specific regions with serious telecom fraud”**: assessment.
2. **“Temporary risk prevention measures”**: scope and duration.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 35 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RegionalMeasures` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RegionalMeasures.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
