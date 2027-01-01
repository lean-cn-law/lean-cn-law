# Patent terms and term compensation: Patent Law Art. 42

[中文](../../../topics/civil-commercial/patent-term-compensation.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentTermAndCompensation.lean) · [Mapping shard](../../mapping/civil-commercial/patent-term-compensation.md)

Article 42 has three paragraphs covering patent terms (20/10/15 years), grant-delay compensation (4/3 year thresholds), and new drug patent compensation (≤5 years compensation, ≤14 years total effective term).

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `PatentTerm` and other modules.
- Not included: specific findings on filing date, substantive examination request date, marketing approval and delay causes.

## Boundary checked by the model

- **Art. 42 para. 1 (invention)**: calculated from filing date ∧ term years = 20.
- **Art. 42 para. 1 (utility model)**: calculated from filing date ∧ term years = 10.
- **Art. 42 para. 1 (design)**: calculated from filing date ∧ term years = 15.
- **Art. 42 para. 2**: 4 years from filing ∧ 3 years from examination request ∧ patentee request ∧ unreasonable delay ∧ not applicant-caused → compensation.
- **Art. 42 para. 3**: new drug marketed in China ∧ patentee request → compensation ∧ compensation ≤ 5 years ∧ total effective term after approval ≤ 14 years.

## Examples and boundaries

- Para. 1: 19/20/21 (invention), 9/10/11 (utility model), 14/15/16 (design) verify thresholds.
- Para. 2: 4/3 holds; 3/3 and 4/2 not triggered; applicant-caused or no unreasonable delay not triggered; 4/3 with all conditions met but no compensation negated.
- Para. 3: compensation 5 with total effective 14 holds; compensation 6 or total 15 negated; no marketing approval or no request not triggered.

## Questions for legal review

1. **"20/10/15 years" in para. 1**: whether the filing day is counted and whether expiry is extended for holidays.
2. **"Unreasonable delay" in para. 2**: criteria and whether suspension periods are excluded.
3. **"New drug" in para. 3**: scope and link to marketing authorization holders and patent term compensation systems.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 42 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTermAndCompensation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentTermAndCompensation.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
