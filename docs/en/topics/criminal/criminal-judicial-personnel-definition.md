# Scope of judicial personnel: the four duties under Criminal Law Art. 94

[中文](../../../topics/criminal/criminal-judicial-personnel-definition.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/JudicialPersonnelDefinitionCrime.lean) · [Mapping](../../mapping/criminal/criminal-judicial-personnel-definition.md)

Article 94 of the Criminal Law provides: “judicial personnel” as used in this Law means personnel with the duties of investigation, prosecution, adjudication or supervision.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 94.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “duties of investigation”, “duties of prosecution”, “duties of adjudication” and “duties of supervision”; factual determinations of identity and duties; the Article 93 scope of State functionaries.

## Boundaries proved by the model

- **Article 94 (judicial personnel scope)**: has investigation, prosecution, adjudication or supervision duties → judicial personnel.

## Examples and boundaries

- Four-way alternative: any duty established → judicial personnel; all four negated → not; one undetermined with the rest negated → undetermined.

## Questions for legal review

1. **“Duties of investigation”, “duties of prosecution”, “duties of adjudication” and “duties of supervision”**: respective scopes.
2. **Whether non-staff or entrusted persons are included**: left to legal review.
3. **Interaction with the Article 93 scope of State functionaries**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 94 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.JudicialPersonnelDefinitionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/JudicialPersonnelDefinitionCrime.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
