# Close coordination and professional workforce building: Anti-Telecom Fraud Law Art. 7

[中文](../../../topics/criminal/anti-telecom-fraud-coordination.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Coordination.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-coordination.md)

Article 7 of the Anti-Telecom and Online Fraud Law provides: 有关部门、单位在反电信网络诈骗工作中应当密切协作，实现跨行业、跨地域协同配合、快速联动，加强专业队伍建设，有效打击治理电信网络诈骗活动。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “relevant departments and units”, “close cooperation”, “cross-industry/region coordination and rapid linkage”, “professional workforce building” and “effective combating and governance”.

## Boundaries proved by the model

- **Article 7**: relevant departments/units ∧ close cooperation ∧ cross-industry/region coordination ∧ professional team building ∧ effective combating.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Close cooperation”**: mechanism.
2. **“Rapid linkage”**: form.
3. **“Professional workforce building”**: requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 7 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Coordination` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Coordination.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
