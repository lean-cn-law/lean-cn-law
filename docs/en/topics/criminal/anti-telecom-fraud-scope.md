# Territorial and personal scope: Anti-Telecom Fraud Law Art. 3

[中文](../../../topics/criminal/anti-telecom-fraud-scope.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Scope.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-scope.md)

Article 3 of the Anti-Telecom and Online Fraud Law provides: 打击治理在中华人民共和国境内实施的电信网络诈骗活动或者中华人民共和国公民在境外实施的电信网络诈骗活动，适用本法。境外的组织、个人针对中华人民共和国境内实施电信网络诈骗活动的，或者为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助的，依照本法有关规定处理和追究责任。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “within PRC territory”, “abroad by PRC citizens”, “foreign organization or individual” and “products, services or other assistance”.

## Boundaries proved by the model

- **Article 3 para. 1**: in PRC territory ∨ PRC citizen abroad → this Law applies.
- **Article 3 para. 2**: foreign organization/individual ∧ targets PRC or assists targeting PRC.

## Examples and boundaries

- Para. 1 is a disjunction; para. 2 is a two-way conjunction.

## Questions for legal review

1. **“Committed within PRC territory”**: assessment.
2. **“PRC citizen abroad”**: scope.
3. **“Foreign organization or individual”**: identification.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 3 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
