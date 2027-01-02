# Negligence causing damage to or loss of precious cultural relics: elements and fixed-term bounds under Criminal Law Art. 419

[中文](../../../topics/criminal/criminal-precious-relics-loss-negligence.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PreciousRelicsLossNegligenceCrime.lean) · [Mapping](../../mapping/criminal/criminal-precious-relics-loss-negligence.md)

Article 419 of the Criminal Law provides: state organ personnel who are grossly negligent, causing damage to or loss of precious cultural relics, with serious consequences — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 419; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “state organ personnel”, “gross negligence”, “precious cultural relics”, “damage”, “loss” and “serious consequences”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 419 (elements)**: state organ personnel are grossly negligent ∧ (causes damage to ∨ causes loss of precious cultural relics) ∧ serious consequences → elements established.
- **Article 419 fixed-term bounds**: up to three years = 6–36 months (criminal detention not modeled).

## Examples and boundaries

- Conjunction plus alternative: where gross negligence and serious consequences both hold, at least one of damage or loss established → established; gross negligence or serious consequences negated, or both damage and loss negated → negated; where gross negligence and serious consequences both hold, one consequence undetermined and the other established → established, one consequence undetermined and the other negated → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Precious cultural relics”**: scope and grading.
2. **“Gross negligence”**: the assessment standard.
3. **“Damage” and “loss”**: forms of conduct and result assessment.
4. **“Serious consequences”**: the assessment standard.
5. **Concurrence with dereliction of duty and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 419 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PreciousRelicsLossNegligenceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PreciousRelicsLossNegligenceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
