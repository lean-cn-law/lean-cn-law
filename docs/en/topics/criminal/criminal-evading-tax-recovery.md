# Evading recovery of tax arrears: elements, amount-tiered penalties and fine range under Criminal Law Art. 203

[中文](../../../topics/criminal/criminal-evading-tax-recovery.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/EvadingTaxRecoveryCrime.lean) · [Mapping](../../mapping/criminal/criminal-evading-tax-recovery.md)

Article 203 of the Criminal Law provides: a taxpayer who owes tax payable, transfers or conceals property so that the tax authority cannot recover the tax owed, where the amount is at least 10,000 yuan and less than 100,000 yuan, is punished with fixed-term imprisonment of not more than three years or criminal detention, and with a fine of one to five times the tax owed imposed in addition or alone; where the amount is 100,000 yuan or more, with fixed-term imprisonment of not less than three years and not more than seven years, and a fine of one to five times the tax owed. This topic verifies the elements, the amount-tiered penalties, the fixed-term bounds, the fine range and the unit-crime referral of the crime of evading recovery of tax arrears.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 203; supporting sources are Article 45 (term of fixed-term imprisonment), Article 99 (above, below and within include the number itself) and Article 211 (unit-crime referral).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “taxpayer”, “owes tax payable”, “transfers or conceals property”, “causes the tax authority to be unable to recover”, “unit” and “directly responsible persons in charge and other directly responsible persons”; criminal detention; the application of “in addition or alone” and “in addition” fines; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Elements**: taxpayer ∧ owes tax payable ∧ transfers or conceals property ∧ causes the tax authority to be unable to recover → elements of the crime of evading recovery of tax arrears established; the elements are negated if any of the four fails.
- **Two penalty tiers**: elements established ∧ unrecovered tax at least 10,000 yuan and less than 100,000 yuan (1_000_000 ≤ amount < 10_000_000 fen) → basic tier; elements established ∧ 100,000 yuan or more (10_000_000 fen or more) → three to seven years tier; the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: not more than three years is 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model.
- **100,000 yuan or more tier fixed-term bounds**: not less than three years and not more than seven years is 36–84 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.
- **Fine range**: tax owed must be positive; the fine is one to five times the tax owed (tax owed ≤ fine ≤ 5 × tax owed).
- **Article 211 unit-crime referral**: unit ∧ commits the crime under Article 203 → a fine on the unit and punishment of the directly responsible persons in charge and other directly responsible persons under Article 203.

## Worked examples and edges

- Elements: all four established → established; the subject is not a taxpayer → negated; no tax payable owed → negated; no transfer or concealment of property → negated; no failure of recovery → negated; taxpayer undetermined while the other three are established → undetermined.
- Amount tiers: 999_999 fen (9,999.99 yuan) both tiers negated; 1_000_000 fen (exactly 10,000 yuan) basic tier established, second tier negated; 9_999_999 fen (99,999.99 yuan) basic tier established, second tier negated; 10_000_000 fen (exactly 100,000 yuan) basic tier negated, second tier established; elements negated while the amount is 10_000_000 fen → both tiers negated; elements undetermined while the amount is 1_000_000 fen → basic tier undetermined, second tier negated.
- Month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; second tier 35 negated / 36 and 84 established / 85 negated.
- Fine edges: tax owed 0 and fine 0 → negated (base guard); with tax owed 10_000 fen, fine 9_999 fen negated / 10_000 fen established / 50_000 fen established / 50_001 fen negated.

## Questions for legal review

1. **Meaning of “amount”**: it refers to the tax arrears the tax authority cannot recover; how the specific amount is determined and its relation to tax administrative procedure.
2. **“Transferring or concealing property”**: the scope of the means and its boundary with civil dispositions.
3. **“In addition or alone” versus “in addition”**: the difference in fine application between the basic tier and the second tier, and the concurrence of fines and administrative fines.
4. **Unit crime**: the Article 211 referral to Article 203 and the scope of directly responsible persons.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 203 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EvadingTaxRecoveryCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two penalty tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EvadingTaxRecoveryCrime.lean --check-downstream`: 24 candidates generated (23 valid, 1 invalid), killed 23/23 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第203条.md`, `第211条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-evading-tax-recovery.json`](../../../../data/semantic_coverage/criminal-evading-tax-recovery.json).
