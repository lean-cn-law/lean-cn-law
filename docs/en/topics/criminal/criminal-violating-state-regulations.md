# Definition of violating State regulations: the two categories under Criminal Law Art. 96

[中文](../../../topics/criminal/criminal-violating-state-regulations.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ViolatingStateRegulationsCrime.lean) · [Mapping](../../mapping/criminal/criminal-violating-state-regulations.md)

Article 96 of the Criminal Law provides: “violating State regulations” as used in this Law means violating the laws and decisions enacted by the National People's Congress and its Standing Committee, or the administrative regulations formulated, administrative measures prescribed, or decisions and orders issued by the State Council.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 96.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “laws and decisions enacted by the National People's Congress and its Standing Committee” and “administrative regulations formulated, administrative measures prescribed, or decisions and orders issued by the State Council”; validity, hierarchy and application of specific normative documents.

## Boundaries proved by the model

- **Article 96 (violating State regulations)**: violates NPC and Standing Committee laws and decisions ∨ violates State Council administrative regulations, prescribed administrative measures, decisions and orders → violating State regulations.

## Examples and boundaries

- Two-way alternative: either category established → violating State regulations; both negated → not; one undetermined with the other negated → undetermined.

## Questions for legal review

1. **“Laws and decisions”**: scope.
2. **“Administrative regulations, prescribed administrative measures, decisions and orders”**: scope.
3. **Whether departmental rules and local regulations are included**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 96 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ViolatingStateRegulationsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ViolatingStateRegulationsCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
