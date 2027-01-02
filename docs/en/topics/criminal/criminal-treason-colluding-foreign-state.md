# Treason by colluding with a foreign state: elements and fixed-term bounds under Criminal Law Art. 102

[中文](../../../topics/criminal/criminal-treason-colluding-foreign-state.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/TreasonColludingForeignStateCrime.lean) · [Mapping](../../mapping/criminal/criminal-treason-colluding-foreign-state.md)

Article 102 of the Criminal Law provides: colluding with a foreign state to endanger the sovereignty, territorial integrity and security of the PRC — life imprisonment or fixed-term imprisonment of ten years or more. Colluding with overseas institutions, organizations or individuals to commit the crime in the preceding paragraph is punished under the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 102; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “colluding with a foreign state”, “colluding with overseas institutions, organizations or individuals” and “endangering sovereignty, territorial integrity and security”; life imprisonment; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 102 para. 1 (elements)**: colludes with a foreign state ∧ endangers the sovereignty, territorial integrity and security of the PRC → elements established.
- **Article 102 fixed-term bounds**: ten years or more, capped at fifteen years by Article 45 = 120–180 months (life imprisonment not modeled).
- **Article 102 para. 2 (elements)**: colludes with overseas institutions, organizations or individuals ∧ commits the crime in the preceding paragraph → punished under the preceding paragraph.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Month bounds: 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“Colluding with a foreign state”**: meaning and forms.
2. **“Endangering the sovereignty, territorial integrity and security of the PRC”**: the assessment standard.
3. **“Overseas institutions, organizations or individuals”**: scope.
4. **Application of life imprisonment**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 102 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TreasonColludingForeignStateCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TreasonColludingForeignStateCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
