# Legality principle: Criminal Law Art. 3

[中文](../../../topics/criminal/criminal-legality-principle.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/LegalityPrincipleCrime.lean) · [Mapping](../../mapping/criminal/criminal-legality-principle.md)

Article 3 of the Criminal Law provides: where the law expressly provides that an act is a crime, the offender shall be convicted and punished according to law; where the law does not expressly provide that an act is a crime, the offender shall not be convicted and punished.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 3.
- Distinct from the existing modules; no duplication.
- Not covered: the scope of “expressly provided by law”, legal interpretation (including the prohibition of analogy) and the elements of specific offences.

## Boundaries proved by the model

- **Article 3 (legality principle)**: law expressly provides for the crime → convicted and punished according to law; law does not expressly provide → shall not be convicted and punished; the two tiers are exclusive and exhaustive.

## Examples and boundaries

- Express provision established → first tier established, second negated; not expressly provided → second tier established; undetermined → both tiers undetermined.

## Questions for legal review

1. **“Expressly provided by law”**: scope (law, judicial interpretations).
2. **Prohibition of analogy and methods of interpretation**: left to legal review.
3. **Relation to other principles (Articles 4 and 5)**: modeled separately.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 3 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LegalityPrincipleCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.LegalityPrincipleCrime.lean --check-downstream` generated 5 candidates (5 valid, 0 invalid), killed 5/5 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
