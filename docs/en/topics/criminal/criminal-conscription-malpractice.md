# Accepting or transporting unqualified recruits: elements and fixed-term bounds under Criminal Law Art. 374

[中文](../../../topics/criminal/criminal-conscription-malpractice.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ConscriptionMalpracticeCrime.lean) · [Mapping](../../mapping/criminal/criminal-conscription-malpractice.md)

Article 374 of the Criminal Law provides: engaging in favouritism and malpractice in conscription work, accepting or transporting unqualified recruits, if the circumstances are serious — up to three years or criminal detention; causing particularly serious consequences: three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 374; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “conscription work”, “favouritism and malpractice”, “unqualified recruits”, “serious circumstances” and “particularly serious consequences”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 374 (elements)**: engages in favouritism and malpractice in conscription work ∧ accepts or transports unqualified recruits ∧ serious circumstances → elements established.
- **Article 374 (two penalty tiers)**: elements established and no particularly serious consequences → basic tier; elements established and particularly serious consequences → aggravated tier; the tiers are exclusive.
- **Article 374 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to seven years = 36–84 months.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; no element negated and at least one undetermined → undetermined; all established → established.
- Exclusivity: when elements are established and particularly serious consequences are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“Favouritism and malpractice in conscription work”**: forms and scope of conduct.
2. **“Accepts or transports unqualified recruits”**: manners of conduct (receiving, sending, etc.).
3. **“Serious circumstances” and “particularly serious consequences”**: the assessment standard.
4. **Relationship with abuse of power and other offences**: concurrence or statutory concurrence is left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 374 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ConscriptionMalpracticeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` is checked in CI.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ConscriptionMalpracticeCrime.lean --check-downstream` generated 51 candidates. The local run sampled 24 under the default cap. All 24 were valid and killed.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
