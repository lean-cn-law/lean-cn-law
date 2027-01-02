# Stealing, spying, buying or illegally providing state secrets or intelligence for overseas entities: elements and fixed-term bounds under Criminal Law Art. 111

[中文](../../../topics/criminal/criminal-overseas-secrets.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/OverseasSecretsCrime.lean) · [Mapping](../../mapping/criminal/criminal-overseas-secrets.md)

Article 111 of the Criminal Law provides: stealing, spying, buying or illegally providing state secrets or intelligence for overseas institutions, organizations or individuals — five to ten years; if the circumstances are especially serious: ten years or more, or life imprisonment; if the circumstances are relatively minor: up to five years, criminal detention, public surveillance or deprivation of political rights.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 111; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “overseas institutions, organizations or individuals”, “stealing, spying, buying or illegally providing”, “state secrets or intelligence”, “especially serious circumstances” and “relatively minor circumstances”; life imprisonment, criminal detention, public surveillance and deprivation of political rights; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 111 (elements)**: for overseas institutions, organizations or individuals ∧ steals, spies, buys or illegally provides state secrets or intelligence → elements established.
- **Article 111 especially-serious tier**: elements established ∧ especially serious circumstances → ten years or more, or life imprisonment; elements established ∧ not especially serious → basic or minor tier; the two are exclusive.
- **Article 111 minor-circumstances tier**: elements established ∧ relatively minor circumstances → up to five years, criminal detention, public surveillance or deprivation of political rights; elements established ∧ not relatively minor → basic or especially serious tier; the two are exclusive.
- **Article 111 fixed-term bounds**: basic tier five to ten years = 60–120 months; especially-serious tier ten years or more, capped at fifteen years by Article 45 = 120–180 months; minor tier up to five years = 6–60 months.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Gradation split: when especially serious circumstances are undetermined, both “especially serious tier” and “not especially serious” are undetermined; same for relatively minor circumstances.
- Month bounds: in the 60–120 tier, 59 negated, 60 and 120 established, 121 negated; in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated; in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **“Overseas institutions, organizations or individuals”**: scope.
2. **“Stealing, spying, buying or illegally providing”**: the four modes and the scope of “illegally providing”.
3. **“State secrets or intelligence”**: scope.
4. **“Especially serious circumstances” and “relatively minor circumstances”**: the assessment standard and their mutual exclusivity.
5. **Boundary with Article 110 (espionage)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 111 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OverseasSecretsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OverseasSecretsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
