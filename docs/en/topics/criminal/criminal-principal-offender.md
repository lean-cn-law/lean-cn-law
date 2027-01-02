# Principal offender and criminal group: requirements and punishment scope under Criminal Law Art. 26

[中文](../../../topics/criminal/criminal-principal-offender.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PrincipalOffenderCrime.lean) · [Mapping](../../mapping/criminal/criminal-principal-offender.md)

Article 26 of the Criminal Law provides: a person who organizes or leads a criminal group in criminal activities, or plays a major role in a joint crime, is a principal offender. A criminal group is a relatively stable criminal organization formed by three or more persons for the purpose of jointly committing crimes. A ringleader who organizes or leads a criminal group is punished according to all crimes committed by the group. A principal offender other than those in the third paragraph is punished according to all crimes he participated in or organized or directed.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 26.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “organizing or leading a criminal group”, “playing a major role in a joint crime”, “relatively stable criminal organization” and “all crimes”; Articles 27–29 (accessory, coerced accomplice, instigator); combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 26 para. 1 (principal offender)**: organizes or leads a criminal group in criminal activities ∨ plays a major role in a joint crime → principal offender established.
- **Article 26 para. 2 (criminal group)**: three or more members ∧ formed to commit crimes jointly ∧ relatively stable criminal organization → criminal group established.
- **Article 26 paras. 3–4 (punishment scope)**: ringleader of the criminal group → punished according to all crimes committed by the group; principal offenders other than para. 3 → punished according to all crimes participated in or organized or directed; the tiers are exclusive.

## Examples and boundaries

- Principal offender: either alternative established → established; both negated → negated; one undetermined with the other negated → undetermined.
- Criminal group: 2 members negated, 3 and 4 members established (with other elements established); any element negated → negated; with no element negated, an undetermined element → undetermined.
- Punishment scope: ringleader → first tier established, second negated; principal but not ringleader → second tier established; ringleader status undetermined → both undetermined.

## Questions for legal review

1. **“Plays a major role in a joint crime”**: the assessment standard.
2. **“Relatively stable criminal organization”**: the assessment standard.
3. **“All crimes” and “all crimes participated in or organized or directed”**: scope and interaction with Article 69 combined punishment.
4. **Articles 27–29 (accessory, coerced accomplice, instigator)**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 26 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalOffenderCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrincipalOffenderCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
