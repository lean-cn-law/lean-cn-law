# Procedure for commutation of punishment: recommendation, collegial panel and legal procedure under Criminal Law Art. 79

[中文](../../../topics/criminal/criminal-commutation-procedure.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CommutationProcedureCrime.lean) · [Mapping](../../mapping/criminal/criminal-commutation-procedure.md)

Article 79 of the Criminal Law provides: for commutation of punishment of an offender, the executing authority shall submit a written recommendation for commutation to an intermediate people's court or above. The people's court shall form a collegial panel to hear the case and, where it is confirmed that there are facts of true repentance or meritorious service, rule to commute the punishment. Punishment shall not be commuted without legal procedure.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 79.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “executing authority”, “intermediate people's court or above”, “facts of true repentance or meritorious service” and “legal procedure”; the conditions and limits of commutation under Article 78.

## Boundaries proved by the model

- **Article 79 (recommendation, collegial panel and ruling)**: executing authority submits recommendation ∧ court forms collegial panel ∧ repentance or meritorious service confirmed → shall rule to commute.
- **Article 79 (no commutation without legal procedure)**: legal procedure followed → requirement satisfied.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Legal procedure requirement: followed → established, not followed → negated.

## Questions for legal review

1. **“Executing authority”**: specific organ.
2. **“Intermediate people's court or above”**: jurisdiction.
3. **“Facts of true repentance or meritorious service”**: the assessment standard.
4. **“Legal procedure”**: content and interaction with Article 78.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 79 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommutationProcedureCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommutationProcedureCrime.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
