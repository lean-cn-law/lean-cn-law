# Prior-conviction reporting duty: elements and numeric thresholds under Criminal Law Art. 100

[中文](../../../topics/criminal/criminal-prior-conviction-report.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PriorConvictionReportCrime.lean) · [Mapping](../../mapping/criminal/criminal-prior-conviction-report.md)

Article 100 of the Criminal Law provides: a person who has lawfully suffered criminal punishment shall, when enlisting in the armed forces or seeking employment, truthfully report to the relevant unit that he has suffered criminal punishment, and shall not conceal it. A person who committed the crime under eighteen years of age and was sentenced to fixed-term imprisonment of five years or less is exempt from the reporting duty in the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 100; supporting source is Article 99 (above, below and within include the number itself).
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “lawfully suffered criminal punishment”, “enlistment or employment”, “truthfully report”, “shall not conceal” and “the relevant unit”, and the consequences of breach; numeric treatment of other penalty types under “five years or less”.

## Boundaries proved by the model

- **Article 100 para. 1 (reporting duty)**: lawfully suffered criminal punishment ∧ at enlistment or employment → reporting duty established.
- **Article 100 para. 2 (exemption)**: under eighteen at the time of the crime ∧ sentenced to fixed-term imprisonment of five years or less → exempt from the reporting duty in the preceding paragraph.
- **Article 100 para. 2 age threshold**: age at the crime < 18; age ≥ 18 is not.
- **Article 100 para. 2 sentence threshold**: fixed-term months ≤ 60 (five years or less, inclusive); > 60 months is not.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Age bounds: 17 established; 18 negated.
- Month bounds: 59 and 60 established; 61 negated.

## Questions for legal review

1. **“Lawfully suffered criminal punishment”**: scope.
2. **“Enlistment or employment”**: timing and scope.
3. **“Fixed-term imprisonment of five years or less”**: how other penalty types (public surveillance, criminal detention, fines, etc.) relate.
4. **Consequences of breaching the duty**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 100 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PriorConvictionReportCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PriorConvictionReportCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
