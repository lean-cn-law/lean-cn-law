# Unauthorized establishment of financial institutions and forging, altering or transferring their licences: elements, two penalty tiers, fixed-term bounds and fine ranges under Criminal Law Art. 174

[中文](../../../topics/criminal/criminal-unauthorized-financial-institution.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnauthorizedFinancialInstitutionCrime.lean) · [Mapping](../../mapping/criminal/criminal-unauthorized-financial-institution.md)

Article 174 of the Criminal Law provides: paragraph 1, whoever, without approval of the competent department of the State, establishes without authorization a commercial bank, stock exchange, futures exchange, securities company, futures brokerage company, insurance company or other financial institution is punished with fixed-term imprisonment of not more than three years or criminal detention, and a fine, or a standalone fine, of 20,000 to 200,000 yuan; where the circumstances are serious, with fixed-term imprisonment of not less than three years and not more than ten years, and a fine of 50,000 to 500,000 yuan. Paragraph 2: whoever forges, alters or transfers the operating licence or approval document of the above financial institutions is punished in accordance with paragraph 1. Paragraph 3: where a unit commits the crimes in the preceding two paragraphs, the unit is fined and the persons directly in charge and other persons directly responsible are punished in accordance with paragraph 1. This topic verifies the elements, the two penalty tiers, the two fixed-term bounds, the two fine ranges and the unit-crime transference of Article 174.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 174; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “without approval of the competent department of the State”, “establishes without authorization”, “financial institution” (including the specific scope of “other financial institutions” in the list), “forges”, “alters”, “transfers”, “operating licence or approval document”, “serious circumstances”, “unit” and “persons directly in charge and other persons directly responsible”; the discretion over fine amounts; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Para. 1 elements**: without approval of the competent department of the State ∧ establishes a financial institution without authorization → elements established; the elements are negated if either requirement fails.
- **Para. 2 elements**: forges ∨ alters ∨ transfers the operating licence or approval document of a financial institution (three-valued strong Kleene disjunction: established if any conduct is established, negated only if all three are negated, otherwise undetermined) → para. 2 elements established and punished in accordance with para. 1.
- **Two penalty tiers**: para. 1 or para. 2 elements established (three-valued strong Kleene disjunction) ∧ serious circumstances negated → basic tier (fixed-term imprisonment of not more than three years or criminal detention, and a fine, or a standalone fine, of 20,000 to 200,000 yuan); liability basis established ∧ serious circumstances established → aggravated tier (fixed-term imprisonment of not less than three years and not more than ten years, and a fine of 50,000 to 500,000 yuan); the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: the fixed-term part of not more than three years is 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model.
- **Aggravated tier fixed-term bounds**: serious circumstances “not less than three years and not more than ten years” is 36–120 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.
- **Basic tier fine range**: 20,000 to 200,000 yuan, i.e. 2_000_000 to 20_000_000 fen inclusive.
- **Aggravated tier fine range**: 50,000 to 500,000 yuan, i.e. 5_000_000 to 50_000_000 fen inclusive.
- **Para. 3 unit crime**: unit ∧ commits a crime in the preceding two paragraphs → the unit is fined and the persons directly in charge and other persons directly responsible are punished in accordance with para. 1.

## Worked examples and edges

- Para. 1 elements: [without approval established, establishment established] → established; [without approval negated, establishment established] → negated; [without approval established, establishment negated] → negated; [without approval undetermined, establishment established] → undetermined; [without approval negated, establishment undetermined] → negated.
- Para. 2 elements: only forging established → established; only altering established → established; only transferring established → established; all three negated → negated; only forging undetermined → undetermined; only altering undetermined → undetermined.
- Two tiers: [only para. 1 established, serious circumstances negated] → basic tier established, aggravated tier negated; [only para. 2 established, serious circumstances negated] → basic tier established; [only para. 2 established, serious circumstances established] → basic tier negated, aggravated tier established; [both para. 1 and para. 2 negated, serious circumstances established] → both tiers negated; [para. 1 established, serious circumstances undetermined] → basic tier undetermined, aggravated tier undetermined; [both para. 1 and para. 2 negated, serious circumstances undetermined] → both tiers negated.
- Month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; aggravated tier 35 negated / 36 and 120 established / 121 negated.
- Fine edges: basic tier 1_999_999 fen negated / 2_000_000 fen established / 20_000_000 fen established / 20_000_001 fen negated; aggravated tier 4_999_999 fen negated / 5_000_000 fen established / 50_000_000 fen established / 50_000_001 fen negated.
- Unit crime: [unit established, crime in the preceding two paragraphs established] → established; [unit negated, crime established] → negated; [unit established, crime negated] → negated; [unit undetermined, crime established] → undetermined.

## Questions for legal review

1. **“Establishes without authorization”**: the standard for unauthorized establishment (including preparatory work and unauthorized change of institutional scope).
2. **“Other financial institutions”**: the specific scope of “other financial institutions” in the open list of Article 174.
3. **“Serious circumstances”**: the specific circumstances (current judicial interpretation and prosecution standards).
4. **Para. 2 “punished in accordance with paragraph 1”**: whether forging, altering or transferring licences and approval documents applies the same “serious circumstances” tiering discretion as para. 1.
5. **Para. 3 unit crime**: the fine range for the unit and the specific application of paragraph 1 to the responsible persons.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 174 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnauthorizedFinancialInstitutionCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnauthorizedFinancialInstitutionCrime.lean --check-downstream --fail-on-survived`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第174条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-unauthorized-financial-institution.json`](../../../../data/semantic_coverage/criminal-unauthorized-financial-institution.json).
