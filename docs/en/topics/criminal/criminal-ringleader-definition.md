# Definition of ringleader: the two requirements under Criminal Law Art. 97

[中文](../../../topics/criminal/criminal-ringleader-definition.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/RingleaderDefinitionCrime.lean) · [Mapping](../../mapping/criminal/criminal-ringleader-definition.md)

Article 97 of the Criminal Law provides: “ringleader” as used in this Law means an offender who plays an organizing, planning or directing role in a criminal group or a mass crime.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 97.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “criminal group or mass crime” and “organizing, planning or directing role”; Article 26 criminal group provisions; the application of Article 97 in specific chapter provisions.

## Boundaries proved by the model

- **Article 97 (ringleader)**: in a criminal group or mass crime ∧ plays an organizing, planning or directing role → ringleader.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Criminal group or mass crime”**: scope and interaction with Articles 26 and 290.
2. **“Organizing, planning or directing role”**: assessment of the three roles.
3. **Application of “ringleader” in chapter provisions**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 97 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RingleaderDefinitionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RingleaderDefinitionCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
