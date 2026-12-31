# Application of related laws: Anti-Telecom Fraud Law Art. 49

[中文](../../../topics/criminal/anti-telecom-fraud-related-laws.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/RelatedLaws.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-related-laws.md)

Article 49 of the Anti-Telecom and Online Fraud Law provides: 反电信网络诈骗工作涉及的有关管理和责任制度，本法没有规定的，适用《中华人民共和国网络安全法》、《中华人民共和国个人信息保护法》、《中华人民共和国反洗钱法》等相关法律规定。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: scope of management and liability systems, whether this Law provides for them, and the content of related laws.

## Boundaries proved by the model

- **Article 49**: management and liability system ∧ not provided by this Law ∧ related laws apply.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Not provided by this Law”**: interaction with other provisions of this Law.
2. **“And other relevant laws”**: the scope of referenced laws.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 49 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
