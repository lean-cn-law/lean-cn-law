# Absorbing customer funds off the books: elements, two penalty tiers, two fixed-term bounds, two fine ranges and unit-crime referral under Criminal Law Art. 187

[中文](../../../topics/criminal/criminal-absorbing-customer-funds-off-book.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbsorbingCustomerFundsOffBookCrime.lean) · [Mapping](../../mapping/criminal/criminal-absorbing-customer-funds-off-book.md)

Article 187 of the Criminal Law provides: where a member of staff of a bank or other financial institution absorbs customer funds off the books (不入帐), and the amount is huge or major losses are caused, the person is punished with fixed-term imprisonment of not more than five years or criminal detention, and concurrently with a fine of not less than 20,000 yuan and not more than 200,000 yuan; where the amount is especially huge or especially major losses are caused, the person is punished with fixed-term imprisonment of not less than five years, and concurrently with a fine of not less than 50,000 yuan and not more than 500,000 yuan. Where a unit commits the crime of the preceding paragraph, the unit is fined, and the persons directly in charge and other persons directly responsible are punished according to the preceding paragraph. This topic verifies the elements, two penalty tiers, two fixed-term bounds, two fine ranges and the paragraph 2 unit-crime referral.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 187; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “member of staff of a bank or other financial institution”, “absorbs customer funds off the books”, “amount huge”, “causes major losses”, “amount especially huge”, “especially major losses”, “unit” and “persons directly in charge and other persons directly responsible” (including the specific amount standards); criminal detention; the discretion over fine amounts; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Elements**: member of staff of a bank or other financial institution ∧ absorbs customer funds off the books ∧ (amount huge ∨ causes major losses) → elements established; the elements are negated if the subject, the off-book act or the amount/loss requirement fails.
- **Two penalty tiers**: elements established ∧ amount especially huge negated ∧ especially major losses negated → basic tier (fixed-term imprisonment of not more than five years or criminal detention, and concurrently a fine of 20,000–200,000 yuan); elements established ∧ (amount especially huge ∨ especially major losses) → aggravated tier (fixed-term imprisonment of not less than five years, and concurrently a fine of 50,000–500,000 yuan); the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not more than five years or criminal detention” is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention is outside this model.
- **Aggravated tier fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not less than five years” is 60–180 months (Article 99 “not less than” inclusive; Article 45 fifteen-year ceiling).
- **Basic tier fine range**: not less than 20,000 yuan and not more than 200,000 yuan, i.e. 2,000,000 ≤ fine ≤ 20,000,000 fen (inclusive).
- **Aggravated tier fine range**: not less than 50,000 yuan and not more than 500,000 yuan, i.e. 5,000,000 ≤ fine ≤ 50,000,000 fen (inclusive).
- **Unit-crime referral**: unit ∧ commits the crime of paragraph 1 of Article 187 → paragraph 2 is established (the unit is fined, and the persons directly in charge and other persons directly responsible are punished according to the preceding paragraph).

## Worked examples and edges

- Elements: only amount huge established → established; only causes major losses established → established; subject negated → negated; off-book act negated → negated; both amount huge and major losses negated → negated; subject undetermined with the rest established → undetermined; amount huge undetermined with major losses negated → undetermined; off-book act undetermined with amount huge negated → undetermined.
- Tiers: [elements established, amount especially huge negated, especially major losses negated] → basic established, aggravated negated; [established, amount especially huge established, especially major losses negated] → basic negated, aggravated established; [established, amount especially huge negated, especially major losses established] → basic negated, aggravated established; [established, amount especially huge established, especially major losses established] → basic negated, aggravated established; [elements negated, especially huge and especially major losses established] → both negated; [established, amount especially huge undetermined, especially major losses negated] → basic undetermined, aggravated undetermined.
- Month bounds: basic 5 negated / 6 and 60 established / 61 negated; aggravated 59 negated / 60 and 180 established / 181 negated.
- Fine edges: basic 1,999,999 negated / 2,000,000 established / 20,000,000 established / 20,000,001 negated; aggravated 4,999,999 negated / 5,000,000 established / 50,000,000 established / 50,000,001 negated.
- Unit crime: [unit established, crime of preceding paragraph established] → established; [established, negated] → negated; [negated, established] → negated; [unit undetermined, crime established] → undetermined; [unit established, crime undetermined] → undetermined.

## Questions for legal review

1. **“Member of staff of a bank or other financial institution”**: the scope of banks and other financial institutions, and the determination of staff status.
2. **“Absorbs customer funds off the books”**: the meaning of absorbing customer funds, the bookkeeping obligation and the boundary of the “off the books” act (including off-balance-sheet operations and accounts opened in personal names).
3. **“Amount huge”, “causes major losses”, “amount especially huge” and “especially major losses”**: the specific amount and loss standards and calculation basis (current judicial interpretation and prosecution standards).
4. **“Not more than five years”, “not less than five years” and the fine ranges**: the application of Article 99 “above/below include the number itself”, and the discretion over criminal detention and fines.
5. **Unit crime**: the scope of “unit” and the determination of “persons directly in charge and other persons directly responsible”.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 187 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbsorbingCustomerFundsOffBookCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbsorbingCustomerFundsOffBookCrime.lean --check-downstream --fail-on-survived`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- Both paragraphs of Article 187 in the repository match the [official text](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html), including “不入帐” and the wording of the aggravated penalty. All quotations were checked against `corpus/national/cn_08_001/articles/第187条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-absorbing-customer-funds-off-book.json`](../../../../data/semantic_coverage/criminal-absorbing-customer-funds-off-book.json).
