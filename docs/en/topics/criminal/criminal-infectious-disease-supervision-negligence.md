# Dereliction of duty in infectious disease prevention and control: elements and fixed-term bounds under Criminal Law Art. 409

[中文](../../../topics/criminal/criminal-infectious-disease-supervision-negligence.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseSupervisionNegligenceCrime.lean) · [Mapping](../../mapping/criminal/criminal-infectious-disease-supervision-negligence.md)

Article 409 of the Criminal Law provides: personnel of the government health administration departments engaged in infectious disease prevention and control who are grossly negligent, causing the spread or epidemic of infectious diseases, if the circumstances are serious — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 409; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “personnel of the government health administration departments engaged in infectious disease prevention and control”, “gross negligence”, “spread or epidemic of infectious diseases” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 409 (elements)**: government health administration personnel engaged in infectious disease prevention and control are grossly negligent ∧ (causes spread ∨ epidemic) ∧ serious circumstances → elements established.
- **Article 409 fixed-term bounds**: up to three years = 6–36 months (criminal detention not modeled).

## Examples and boundaries

- Conjunction plus alternative: staff grossly negligent ∧ (spread ∨ epidemic) ∧ serious circumstances → established; where staff gross negligence and serious circumstances both hold, either spread or epidemic established suffices; spread undetermined and epidemic established → established, spread undetermined and epidemic negated → undetermined; both spread and epidemic negated, or either gross negligence or serious circumstances negated → negated.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Personnel of the government health administration departments engaged in infectious disease prevention and control”**: scope (including CDC institutions).
2. **“Gross negligence”**: the assessment standard.
3. **“Spread or epidemic of infectious diseases”**: the assessment standard and causation.
4. **“Serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 409 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InfectiousDiseaseSupervisionNegligenceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseSupervisionNegligenceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
