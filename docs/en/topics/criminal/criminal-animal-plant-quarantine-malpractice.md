# Favouritism and malpractice in animal and plant quarantine; dereliction of duty in animal and plant quarantine: elements and fixed-term bounds under Criminal Law Art. 413

[中文](../../../topics/criminal/criminal-animal-plant-quarantine-malpractice.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AnimalPlantQuarantineMalpracticeCrime.lean) · [Mapping](../../mapping/criminal/criminal-animal-plant-quarantine-malpractice.md)

Article 413 of the Criminal Law has two paragraphs: paragraph 1 — quarantine personnel of animal and plant quarantine authorities who engage in favouritism and malpractice by forging quarantine results: up to five years or criminal detention; causing serious consequences: five to ten years. Paragraph 2 — the personnel listed in the preceding paragraph who are grossly negligent, failing to quarantine objects subject to quarantine, or delaying the issuance of quarantine certificates or issuing incorrect certificates, causing major losses to state interests: up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 413; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “quarantine personnel of animal and plant quarantine authorities”, “favouritism and malpractice”, “forging quarantine results”, “gross negligence”, “objects subject to quarantine”, “delaying issuance of certificates”, “issuing incorrect certificates”, “serious consequences” and “major losses”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 413 para. 1 (elements)**: quarantine personnel engage in favouritism and malpractice ∧ forge quarantine results → elements established.
- **Article 413 para. 1 (two penalty tiers)**: elements established and no serious consequences → basic tier; elements established and serious consequences → aggravated tier; the tiers are exclusive.
- **Article 413 para. 1 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five to ten years = 60–120 months.
- **Article 413 para. 2 (elements)**: the personnel listed in the preceding paragraph are grossly negligent ∧ (fail to quarantine ∨ delay issuing certificates ∨ issue incorrect certificates) ∧ cause major losses to state interests → elements established.
- **Article 413 para. 2 fixed-term bounds**: up to three years = 6–36 months.

## Examples and boundaries

- Para. 1 two-way conjunction / para. 2 conjunction plus three alternatives: all conditions established → established; any condition explicitly negated → negated; with no condition negated, an undetermined condition → undetermined.
- Exclusivity (para. 1): when elements are established and serious consequences are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–120 tier, 59 negated, 60 and 120 established, 121 negated; in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Quarantine personnel of animal and plant quarantine authorities”**: scope.
2. **“Forging quarantine results”**: forms of conduct.
3. **“Gross negligence”**: the assessment standard.
4. **“Delaying issuance” and “incorrect issuance”**: forms of conduct.
5. **“Serious consequences” and “major losses”**: the assessment standard.
6. **Concurrence with bribery and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 413 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AnimalPlantQuarantineMalpracticeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AnimalPlantQuarantineMalpracticeCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
