# Combined punishment for a new crime: elements and unserved-term calculation under Criminal Law Art. 71

[中文](../../../topics/criminal/criminal-combined-punishment-new-crime.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentNewCrimeCrime.lean) · [Mapping](../../mapping/criminal/criminal-combined-punishment-new-crime.md)

Article 71 of the Criminal Law provides: after the judgment is pronounced but before the sentence is completely executed, if the convicted offender commits another crime, sentence shall be imposed for the new crime, and punishment shall be decided under Article 69 for the unserved punishment of the former crime and the punishment imposed for the later crime.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 71.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “after judgment pronounced”, “before sentence completed” and “commits a new crime”; the caps and upward/downward rules of Article 69 combined punishment.

## Boundaries proved by the model

- **Article 71 (elements)**: after judgment pronounced ∧ before sentence completed ∧ commits a new crime → elements established.
- **Article 71 (unserved punishment of the former crime)**: already executed ≤ prior sentence ∧ unserved punishment + already executed = prior sentence.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Unserved term: with a prior sentence of 240 months and 12 months executed, 228 months unserved is established; 227 and 229 are negated; 240 executed with 0 unserved is established; 241 executed (exceeding the prior sentence) is negated.

## Questions for legal review

1. **“Unserved punishment of the former crime”**: interaction with Article 69 combined punishment rules.
2. **“Commits another crime”**: the assessment standard.
3. **Article 69 combined punishment rules and the ledger lead on the cap inversion between Articles 70 and 71**: left for an Article 69 model.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 71 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CombinedPunishmentNewCrimeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentNewCrimeCrime.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
