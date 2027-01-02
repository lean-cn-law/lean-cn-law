# Fraudulent issuance of securities: elements, fixed-term and fine ratio bounds under Criminal Law Art. 160

[中文](../../../topics/criminal/criminal-fraudulent-securities-issuance.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FraudulentSecuritiesIssuanceCrime.lean) · [Mapping](../../mapping/criminal/criminal-fraudulent-securities-issuance.md)

Article 160 of the Criminal Law provides: concealing important facts or fabricating major false content in prospectuses, subscription forms, bond offering documents or other offering documents, and issuing shares, corporate or enterprise bonds, depositary receipts or other securities recognized by the State Council according to law, where the amount is huge, the consequences are serious, or other serious circumstances exist — up to five years or criminal detention, and/or a fine; where the amount is especially huge, the consequences are especially serious, or other especially serious circumstances exist: five years or more and a fine. Where controlling shareholders or actual controllers organize or direct the preceding acts — up to five years or criminal detention, and/or a fine of 20% to 100% of the illegally raised funds; in especially serious circumstances: five years or more and a fine of 20% to 100% of the illegally raised funds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 160; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “offering documents”, “concealing important facts or fabricating major false content”, “classes of securities”, “huge amount, serious consequences or other serious circumstances” and “especially huge, especially serious or other especially serious circumstances”; criminal detention and fine; para. 2 controlling shareholders and actual controllers; para. 3 unit crime; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 160 para. 1 (elements)**: conceals important facts or fabricates major false content in offering documents ∧ issues the securities ∧ (huge amount, serious consequences or other serious circumstances) → elements established.
- **Article 160 para. 1 (two penalty tiers)**: elements established and not especially serious → basic tier; elements established and especially serious → aggravated tier; the tiers are exclusive.
- **Article 160 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.
- **Article 160 para. 2 fine ratio bounds**: 100 × fine ≥ 20 × illegally raised funds ∧ 100 × fine ≤ 100 × illegally raised funds (20% to 100% (one time), inclusive, in fen).

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and especially serious circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.
- Fine ratio: with illegally raised funds of 100,000 yuan (10,000,000 fen), 1,999,999 fen (19.99999%) negated, 2,000,000 fen (20%) established, 10,000,000 fen (100%) established, 10,000,001 fen (100.00001%) negated.

## Questions for legal review

1. **“Offering documents”**: scope (prospectuses, subscription forms, offering documents, etc.).
2. **“Concealing important facts or fabricating major false content”**: the assessment standard.
3. **“Classes of securities”**: depositary receipts and other securities recognized by the State Council according to law.
4. **Paras. 2–3 controlling shareholders, actual controllers and unit crimes**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 160 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentSecuritiesIssuanceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FraudulentSecuritiesIssuanceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
