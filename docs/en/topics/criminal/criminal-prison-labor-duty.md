# Execution of fixed-term and life imprisonment and participation in labor: the two requirements under Criminal Law Art. 46

[中文](../../../topics/criminal/criminal-prison-labor-duty.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PrisonLaborDutyCrime.lean) · [Mapping](../../mapping/criminal/criminal-prison-labor-duty.md)

Article 46 of the Criminal Law provides: offenders sentenced to fixed-term imprisonment or life imprisonment are executed in prisons or other execution premises; those who are able to work shall participate in labor and receive education and reform.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 46.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “sentenced to fixed-term or life imprisonment”, “able to work” and “receive education and reform”; execution arrangements in prisons or other execution premises; specific forms of labor and education.

## Boundaries proved by the model

- **Article 46 (labor, education and reform)**: sentenced to fixed-term or life imprisonment ∧ able to work → shall participate in labor and receive education and reform.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Able to work”**: the assessment standard.
2. **“Receive education and reform”**: content and forms.
3. **Difference from labor remuneration in Article 43 detention**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 46 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrisonLaborDutyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrisonLaborDutyCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
