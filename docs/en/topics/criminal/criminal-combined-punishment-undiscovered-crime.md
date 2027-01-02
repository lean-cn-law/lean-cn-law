# Combined punishment for a newly discovered prior crime: elements and executed-term credit under Criminal Law Art. 70

[中文](../../../topics/criminal/criminal-combined-punishment-undiscovered-crime.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentUndiscoveredCrime.lean) · [Mapping](../../mapping/criminal/criminal-combined-punishment-undiscovered-crime.md)

Article 70 of the Criminal Law provides: after the judgment is pronounced but before the sentence is completely executed, if the convicted offender is found to have committed another crime before the judgment that has not been sentenced, sentence shall be imposed for the newly discovered crime, and punishment shall be decided for the sentences under the two judgments under Article 69. The term already executed shall be counted within the term decided by the new judgment.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 70.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “after judgment pronounced”, “before sentence completed” and “newly discovered prior crime”; the caps and upward/downward rules of Article 69 combined punishment.

## Boundaries proved by the model

- **Article 70 (elements)**: after judgment pronounced ∧ before sentence completed ∧ another crime before judgment is found undisclosed → elements established.
- **Article 70 (credit of executed term)**: already executed ≤ term decided by the new judgment ∧ remaining months + already executed = term decided by the new judgment.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Term credit: with a new judgment term of 60 months and 12 months executed, 48 months remaining is established; 47 and 49 months are negated; 60 months executed with 0 remaining is established; 61 months executed (exceeding the new judgment term) is negated.

## Questions for legal review

1. **“After judgment is pronounced, before execution is completed”**: timing determination.
2. **“Newly discovered prior crime”**: the assessment standard.
3. **Article 69 combined punishment rules**: interaction with the ledger lead on the cap inversion between Articles 70 and 71, left for an Article 69 model.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 70 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CombinedPunishmentUndiscoveredCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentUndiscoveredCrime.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
