# Forging or altering financial instruments: four items, three penalty tiers, fixed-term bounds and fine ranges under Criminal Law Art. 177

[中文](../../../topics/criminal/criminal-financial-instruments.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FinancialInstrumentsCrime.lean) · [Mapping](../../mapping/criminal/criminal-financial-instruments.md)

Article 177 of the Criminal Law provides: whoever, in any of the following circumstances, forges or alters financial instruments is punished with fixed-term imprisonment of not more than five years or criminal detention, and a fine, or a standalone fine, of 20,000 to 200,000 yuan; where the circumstances are serious, with fixed-term imprisonment of not less than five years and not more than ten years, and a fine of 50,000 to 500,000 yuan; where the circumstances are especially serious, with fixed-term imprisonment of not less than ten years or life imprisonment, and a fine of 50,000 to 500,000 yuan or confiscation of property: (1) forging or altering bills of exchange, promissory notes or cheques; (2) forging or altering entrusting collection vouchers, remittance vouchers, bank deposit certificates or other bank settlement vouchers; (3) forging or altering letters of credit or accompanying documents or papers; (4) forging credit cards. Where a unit commits the crime in the preceding paragraph, the unit is fined and the persons directly in charge and other persons directly responsible are punished in accordance with the preceding paragraph. This topic verifies the four-item elements, the three penalty tiers, the three fixed-term bounds, the three fine ranges and the unit-crime transference of Article 177.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 177; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “bills of exchange, promissory notes, cheques”, “entrusting collection vouchers, remittance vouchers, bank deposit certificates or other bank settlement vouchers”, “letters of credit or accompanying documents or papers”, “credit cards”, “serious circumstances”, “especially serious circumstances”, “unit” and “persons directly in charge and other persons directly responsible”; criminal detention; life imprisonment; confiscation of property; the specific application of fines; the discretion over “in addition to or as a standalone fine”; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Para. 1 elements**: one of items (1)–(4) established (three-valued strong Kleene disjunction: established if any item is established, negated only if all four are negated, otherwise undetermined) → elements established; negated if all four fail.
- **Three penalty tiers**: elements established ∧ serious and especially serious circumstances both negated → basic tier (fixed-term imprisonment of not more than five years or criminal detention, and a fine, or a standalone fine, of 20,000 to 200,000 yuan); elements established ∧ serious circumstances established ∧ especially serious circumstances negated → serious tier (fixed-term imprisonment of not less than five years and not more than ten years, and a fine of 50,000 to 500,000 yuan); elements established ∧ especially serious circumstances established → especially serious tier (fixed-term imprisonment of not less than ten years or life imprisonment, and a fine of 50,000 to 500,000 yuan or confiscation of property); the three tiers are mutually exclusive (especially serious takes precedence over serious).
- **Basic tier fixed-term bounds**: the fixed-term part of not more than five years is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model.
- **Serious tier fixed-term bounds**: not less than five years and not more than ten years is 60–120 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.
- **Especially serious tier fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not less than ten years or life imprisonment” is 120–180 months (Article 45 fifteen-year ceiling; Article 99 “not less than” inclusive); life imprisonment, fines and confiscation are outside this model.
- **Basic tier fine range**: 20,000 to 200,000 yuan, i.e. 2_000_000 to 20_000_000 fen inclusive.
- **Serious tier fine range**: 50,000 to 500,000 yuan, i.e. 5_000_000 to 50_000_000 fen inclusive.
- **Especially serious tier fine range**: 50,000 to 500,000 yuan, i.e. 5_000_000 to 50_000_000 fen inclusive; “confiscation of property” is outside this model.
- **Para. 2 unit crime**: unit ∧ commits the crime in the preceding paragraph → the unit is fined and the persons directly in charge and other persons directly responsible are punished in accordance with the preceding paragraph.

## Worked examples and edges

- Elements: only item (1) established → established; only item (2) established → established; only item (3) established → established; only item (4) established → established; all four negated → negated; item (1) undetermined and the rest negated → undetermined; item (2) undetermined and the rest negated → undetermined.
- Tiers: [elements established, serious negated, especially serious negated] → basic tier established; [elements established, serious established, especially serious negated] → serious tier established; [elements established, especially serious established] → especially serious tier established; [elements established, serious established, especially serious established] → especially serious tier established, the others negated; [elements negated, serious established, especially serious established] → all three tiers negated; [elements established, serious undetermined, especially serious negated] → basic tier undetermined, serious tier undetermined, especially serious tier negated.
- Month bounds: basic tier 5 negated / 6 and 60 established / 61 negated; serious tier 59 negated / 60 and 120 established / 121 negated; especially serious tier 119 negated / 120 and 180 established / 181 negated.
- Fine edges: basic tier 1_999_999 fen negated / 2_000_000 fen established / 20_000_000 fen established / 20_000_001 fen negated; serious tier and especially serious tier 4_999_999 fen negated / 5_000_000 fen established / 50_000_000 fen established / 50_000_001 fen negated.
- Unit crime: [unit established, crime in the preceding paragraph established] → established; [unit negated, crime established] → negated; [unit established, crime negated] → negated; [unit undetermined, crime established] → undetermined.

## Questions for legal review

1. **Boundary of the four instrument categories**: the open scope of “other bank settlement vouchers” in item (2); the scope of “accompanying documents or papers” in item (3); item (4) lists only “forging credit cards” and not “altering credit cards”.
2. **“Serious circumstances” and “especially serious circumstances”**: the specific circumstances (current judicial interpretation and prosecution standards).
3. **Especially serious tier “fixed-term imprisonment of not less than ten years or life imprisonment”**: the conditions for life imprisonment; this model verifies only the fixed-term part of 120–180 months.
4. **Para. 2 unit crime**: the fine range for the unit and the specific application of the preceding paragraph to the responsible persons.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 177 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FinancialInstrumentsCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the three tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FinancialInstrumentsCrime.lean --check-downstream --fail-on-survived`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第177条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-financial-instruments.json`](../../../../data/semantic_coverage/criminal-financial-instruments.json).
