# Supplementary application of procedural law: Foreign State Immunity Law Art. 16

[中文](../../../topics/constitutional/foreign-state-immunity-procedural-fallback.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Immunity/ProceduralFallback.lean) · [Mapping](../../mapping/constitutional/foreign-state-immunity-procedural-fallback.md)

Article 16 of the Foreign State Immunity Law provides: 对于外国国家及其财产民事案件的审判和执行程序，本法没有规定的，适用中华人民共和国的民事诉讼法律以及其他相关法律的规定。

## Sources and scope

- The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01).
- Distinct from the existing `Immunity` modules; no duplication.
- Not covered: specific assessment of proceedings, absence of provision and supplementary application.

## Boundaries proved by the model

- **Article 16**: trial and enforcement proceedings in civil cases involving foreign states and their property ∧ this Law has no provision ∧ PRC civil procedure law and other relevant laws apply.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“This Law has no provision”**: coordination with other provisions of this Law.
2. **“Other relevant laws”**: scope and order of application.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 16 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
