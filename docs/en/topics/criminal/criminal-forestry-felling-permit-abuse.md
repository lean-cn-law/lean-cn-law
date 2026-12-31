# Illegally issuing forestry felling permits: elements and fixed-term bounds under Criminal Law Art. 407

[中文](../../../topics/criminal/criminal-forestry-felling-permit-abuse.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ForestryFellingPermitAbuseCrime.lean) · [Mapping](../../mapping/criminal/criminal-forestry-felling-permit-abuse.md)

Article 407 of the Criminal Law provides: forestry authority personnel who, in violation of the Forestry Law, issue forestry felling permits beyond the approved annual felling quota or abuse the issuance of forestry felling permits in violation of regulations, if the circumstances are serious and forests are seriously damaged — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 407; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “forestry authority personnel”, “violation of the Forestry Law”, “approved annual felling quota”, “abuse of permit issuance”, “serious circumstances” and “serious damage to forests”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 407 (elements)**: forestry authority personnel violate the Forestry Law ∧ (over-quota issuance ∨ abusive issuance) ∧ serious circumstances ∧ serious damage to forests → elements established.
- **Article 407 fixed-term bounds**: up to three years = 6–36 months (criminal detention not modeled).

## Examples and boundaries

- Conjunction plus alternative: violation of the Forestry Law and (over-quota issuance ∨ abusive issuance) and serious circumstances and serious forest damage → established; any element negated → negated; both over-quota and abusive issuance negated → negated; one issuance form undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Forestry authority personnel”**: scope.
2. **“Approved annual felling quota”**: determination and calculation.
3. **“Abuse of issuance of forestry felling permits in violation of regulations”**: forms of conduct.
4. **“Serious circumstances” and “serious damage to forests”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 407 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForestryFellingPermitAbuseCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForestryFellingPermitAbuseCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
