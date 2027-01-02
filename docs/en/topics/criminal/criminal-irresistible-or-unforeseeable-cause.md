# Irresistible force and unforeseeable accident: the three requirements for non-crime under Criminal Law Art. 16

[中文](../../../topics/criminal/criminal-irresistible-or-unforeseeable-cause.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IrresistibleOrUnforeseeableCauseCrime.lean) · [Mapping](../../mapping/criminal/criminal-irresistible-or-unforeseeable-cause.md)

Article 16 of the Criminal Law provides: although an act objectively causes a harmful result, if it is not due to intent or negligence but is caused by an irresistible or unforeseeable cause, it is not a crime.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 16.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “irresistible”, “unforeseeable” and “intent or negligence”; the elements of Articles 14 and 15.

## Boundaries proved by the model

- **Article 16 (irresistible or unforeseeable cause)**: act objectively caused harmful result ∧ not due to intent or negligence ∧ caused by irresistible or unforeseeable cause → not a crime.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Irresistible”**: the assessment standard.
2. **“Unforeseeable”**: the standard of foreseeability.
3. **“Not due to intent or negligence”**: interaction with Articles 14 and 15.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 16 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IrresistibleOrUnforeseeableCauseCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.IrresistibleOrUnforeseeableCauseCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
