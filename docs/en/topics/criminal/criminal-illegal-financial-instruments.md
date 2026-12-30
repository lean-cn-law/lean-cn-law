# Illegally issuing financial instruments: elements, two penalty tiers, two fixed-term bounds and unit-crime referral under Criminal Law Art. 188

[中文](../../../topics/criminal/criminal-illegal-financial-instruments.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalFinancialInstrumentsIssuanceCrime.lean) · [Mapping](../../mapping/criminal/criminal-illegal-financial-instruments.md)

Article 188 of the Criminal Law provides: where a member of staff of a bank or other financial institution, in violation of regulations, issues a letter of credit or other guarantee letter, negotiable instrument, certificate of deposit or credit reference certificate for another person, and the circumstances are serious, the person is punished with fixed-term imprisonment of not more than five years or criminal detention; where the circumstances are especially serious, the person is punished with fixed-term imprisonment of not less than five years. Where a unit commits the crime of the preceding paragraph, the unit is fined, and the persons directly in charge and other persons directly responsible are punished according to the preceding paragraph. This topic verifies the elements, two penalty tiers, two fixed-term bounds and the paragraph 2 unit-crime referral.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 188; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “member of staff of a bank or other financial institution”, “violates regulations”, “issues for another person”, “letter of credit”, “other guarantee letter”, “negotiable instrument”, “certificate of deposit”, “credit reference certificate”, “circumstances serious”, “circumstances especially serious”, “unit” and “persons directly in charge and other persons directly responsible”; criminal detention; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Elements**: member of staff of a bank or other financial institution ∧ violates regulations ∧ issues for another person ∧ (letter of credit ∨ other guarantee letter ∨ negotiable instrument ∨ certificate of deposit ∨ credit reference certificate) ∧ circumstances serious → elements established; the elements are negated if the subject, the violation, the issuance, any of the five instruments or the seriousness requirement fails.
- **Two penalty tiers**: elements established ∧ circumstances especially serious negated → basic tier (fixed-term imprisonment of not more than five years or criminal detention); elements established ∧ circumstances especially serious → aggravated tier (fixed-term imprisonment of not less than five years); the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not more than five years or criminal detention” is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention is outside this model.
- **Aggravated tier fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not less than five years” is 60–180 months (Article 99 “not less than” inclusive; Article 45 fifteen-year ceiling).
- **Unit-crime referral**: unit ∧ commits the crime of paragraph 1 of Article 188 → paragraph 2 is established (the unit is fined, and the persons directly in charge and other persons directly responsible are punished according to the preceding paragraph).

## Worked examples and edges

- Elements: only a letter of credit established → established; only another guarantee letter established → established; only a negotiable instrument established → established; only a certificate of deposit established → established; only a credit reference certificate established → established; subject negated → negated; violation negated → negated; issuance for another person negated → negated; all five instruments negated → negated; circumstances serious negated → negated; subject undetermined with the rest established → undetermined; credit reference certificate undetermined with the other four negated → undetermined; credit reference certificate undetermined and seriousness negated → negated.
- Tiers: [elements established, circumstances especially serious negated] → basic established, aggravated negated; [established, especially serious established] → basic negated, aggravated established; [elements negated, especially serious established] → both negated; [elements negated, especially serious negated] → both negated; [established, especially serious undetermined] → basic undetermined, aggravated undetermined; [elements undetermined, especially serious negated] → basic undetermined, aggravated negated.
- Month bounds: basic 5 negated / 6 and 60 established / 61 negated; aggravated 59 negated / 60 and 180 established / 181 negated.
- Unit crime: [unit established, crime of preceding paragraph established] → established; [established, negated] → negated; [negated, established] → negated; [unit undetermined, crime established] → undetermined; [unit established, crime undetermined] → undetermined.

## Questions for legal review

1. **“Member of staff of a bank or other financial institution”**: the scope of banks and other financial institutions, and the determination of staff status.
2. **“In violation of regulations”**: the scope of the violated regulations (laws, administrative regulations, departmental rules, internal rules and business rules) and how they are invoked.
3. **The five financial instruments**: the meaning and scope of “letter of credit”, “other guarantee letter”, “negotiable instrument”, “certificate of deposit” and “credit reference certificate”, and the catch-all boundary of “other guarantee letter”.
4. **“Circumstances serious” and “circumstances especially serious”**: the specific standards (current judicial interpretation and prosecution standards) and their relationship with “in violation of regulations”.
5. **“Not more than five years”, “not less than five years” and unit crime**: the application of Article 99 “above/below include the number itself”; criminal detention and sentencing discretion; the determination of “unit” and “persons directly in charge and other persons directly responsible”.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 188 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalFinancialInstrumentsIssuanceCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalFinancialInstrumentsIssuanceCrime.lean --check-downstream --fail-on-survived`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第188条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-illegal-financial-instruments.json`](../../../../data/semantic_coverage/criminal-illegal-financial-instruments.json).
