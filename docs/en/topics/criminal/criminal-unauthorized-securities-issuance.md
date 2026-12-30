# Unauthorized issuance of stocks or company or enterprise bonds: elements, fixed-term bounds, percentage fine of illegally raised funds and unit-crime transference under Criminal Law Art. 179

[中文](../../../topics/criminal/criminal-unauthorized-securities-issuance.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnauthorizedSecuritiesIssuanceCrime.lean) · [Mapping](../../mapping/criminal/criminal-unauthorized-securities-issuance.md)

Article 179 of the Criminal Law provides: paragraph 1, whoever, without approval by the competent department of the State, issues stocks or company or enterprise bonds without authorization, where the amount is huge, the consequences are serious, or there are other serious circumstances, is punished with fixed-term imprisonment of not more than five years or criminal detention, and with a fine of not less than one percent and not more than five percent of the illegally raised funds, or a fine only. Paragraph 2: where a unit commits the crime in the preceding paragraph, the unit is fined and the persons directly in charge and other persons directly responsible are punished with fixed-term imprisonment of not more than five years or criminal detention. This topic verifies the elements, fixed-term bounds, percentage fine range of the illegally raised funds and unit-crime transference of Article 179.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 179; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “without approval by the competent department of the State”, “without authorization”, “stocks”, “company or enterprise bonds”, “amount huge”, “consequences serious”, “other serious circumstances”, “illegally raised funds”, “unit” and “persons directly in charge and other persons directly responsible” (including the specific amount standards); criminal detention; the discretion over fine amounts; the application of “and a fine or a fine only”; the fine range for the unit; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Para. 1 elements**: without approval by the competent department of the State ∧ (issues stocks without authorization ∨ issues company or enterprise bonds without authorization) ∧ (amount huge ∨ consequences serious ∨ other serious circumstances) → elements established; the elements are negated if any requirement fails.
- **Para. 1 fixed-term bounds**: the fixed-term part of not more than five years is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model.
- **Para. 1 fine range**: not less than one percent and not more than five percent of the illegally raised funds, i.e. illegally raised funds ≤ 100 × fine ∧ 100 × fine ≤ 5 × illegally raised funds (inclusive, verified by exact integer-fen cross-multiplication); where illegally raised funds are 0 fen only a fine of 0 fen is established.
- **Para. 2 unit crime**: unit ∧ commits the crime in the preceding paragraph → the unit is fined and the persons directly in charge and other persons directly responsible are punished with fixed-term imprisonment of not more than five years or criminal detention.
- **Unit responsible persons fixed-term bounds**: the fixed-term part of “not more than five years” is 6–60 months; criminal detention is outside this model.

## Worked examples and edges

- Elements: without approval established, issues stocks established, other serious circumstances established → established; issues company or enterprise bonds established with amount huge established → established; only serious consequences established with issues stocks established and without approval established → established; without approval negated → negated; both stocks and company or enterprise bonds negated → negated; amount huge, serious consequences and other serious circumstances all negated → negated; [without approval established, issues stocks established, amount huge negated, serious consequences undetermined, other serious circumstances negated] → undetermined; [without approval undetermined, issues stocks established, amount huge established] → undetermined.
- Month bounds: para. 1 5 negated / 6 and 60 established / 61 negated; unit responsible persons 5 negated / 6 and 60 established / 61 negated.
- Fine edges (illegally raised funds 100,000 fen): fine 999 fen negated / 1,000 fen established (1%) / 5,000 fen established (5%) / 5,001 fen negated; (illegally raised funds 0 fen): fine 0 fen established / 1 fen negated; (illegally raised funds 20 fen): fine 1 fen established (exactly 5%); (illegally raised funds 19 fen): fine 1 fen negated.
- Unit crime: [unit established, crime in the preceding paragraph established] → established; [unit negated, crime established] → negated; [unit established, crime negated] → negated; [unit undetermined, crime established] → undetermined.

## Questions for legal review

1. **“Without approval by the competent department of the State” and “without authorization”**: the determination of approval authority, the relation between “without authorization” and lack of approval, and the standard of proof.
2. **“Stocks or company or enterprise bonds”**: the specific scope and distinction of stocks, company bonds and enterprise bonds.
3. **“Amount huge, consequences serious or other serious circumstances”**: the specific amount standards and circumstance criteria for the three seriousness requirements.
4. **“Not less than one percent and not more than five percent of the illegally raised funds”**: the calculation basis of the illegally raised funds, the rounding boundary of fines in integer fen for very small amounts (e.g., no positive integer fine for amounts below 19 fen) and its relation to Article 52 discretionary fines.
5. **Para. 2 unit crime**: the fine range for the unit and the application of “not more than five years” to the responsible persons.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 179 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnauthorizedSecuritiesIssuanceCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnauthorizedSecuritiesIssuanceCrime.lean --check-downstream --fail-on-survived`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第179条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-unauthorized-securities-issuance.json`](../../../../data/semantic_coverage/criminal-unauthorized-securities-issuance.json).
