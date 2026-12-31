# Organizing disabled persons or children to beg: Criminal Law Art. 262-1

[中文](../../../topics/criminal/criminal-organizing-begging.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingBeggingCrime.lean) · [Mapping](../../mapping/criminal/criminal-organizing-begging.md)

Article 262-1 of the Criminal Law provides: 以暴力、胁迫手段组织残疾人或者不满十四周岁的未成年人乞讨的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 262-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “violence or coercion”, “organizing begging”, “disabled persons” and “serious circumstances”; the disability status requirement; sentencing discretion; criminal detention.

## Boundaries proved by the model

- **Article 262-1 (two penalty tiers)**: basic and serious tiers are exclusive.
- **Article 262-1 (age requirement)**: organizes begging ∧ age < 14 → “minors under fourteen”.
- **Article 262-1 fixed-term bounds**: basic 6–36 months; aggravated 36–84 months.

## Examples and boundaries

- Month bounds: 5/6/36/37 for 6–36; 35/36/84/85 for 36–84.
- Age boundary: 13 established, 14 negated.

## Questions for legal review

1. **“Violence or coercion”**: the assessment standard.
2. **“Organizing begging”**: forms of conduct.
3. **“Disabled persons”**: scope.
4. **“Serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 262-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingBeggingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingBeggingCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
