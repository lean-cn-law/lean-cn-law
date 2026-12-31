# Methods of serving process on a foreign state: Foreign State Immunity Law Art. 17

[中文](../../../topics/constitutional/foreign-state-immunity-service-methods.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Immunity/ServiceOfProcessMethods.lean) · [Mapping](../../mapping/constitutional/foreign-state-immunity-service-methods.md)

Article 17 of the Foreign State Immunity Law provides: 中华人民共和国的法院向外国国家送达传票或者其他诉讼文书，应当按照下列方式进行：（一）该外国国家与中华人民共和国缔结或者共同参加的国际条约规定的方式；（二）该外国国家接受且中华人民共和国法律不禁止的其他方式。

## Sources and scope

- The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01).
- Distinct from the existing `Immunity` modules; no duplication.
- Not covered: specific assessment of each service method.

## Boundaries proved by the model

- **Article 17**: method per international treaty ∨ other method accepted by the foreign state and not prohibited by PRC law.

## Examples and boundaries

- Disjunctive: either one suffices; negated if both negated; undetermined if any element undetermined.

## Questions for legal review

1. **“Method provided by international treaty”**: treaty application and reservations.
2. **“Accepted by the foreign state”**: standard of proof of acceptance.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 17 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
