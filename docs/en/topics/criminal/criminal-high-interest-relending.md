# Relending credit funds at high interest: elements, two penalty tiers, fixed-term bounds, illegal-gains multiple fine range and unit-crime transference under Criminal Law Art. 175

[中文](../../../topics/criminal/criminal-high-interest-relending.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/HighInterestRelendingCrime.lean) · [Mapping](../../mapping/criminal/criminal-high-interest-relending.md)

Article 175 of the Criminal Law provides: paragraph 1, whoever, for the purpose of profiting from relending, obtains credit funds from a financial institution by deception and relends them to others at high interest, where the illegal gains are relatively large, is punished with fixed-term imprisonment of not more than three years or criminal detention, and a fine of not less than one time and not more than five times the illegal gains; where the illegal gains are huge, with fixed-term imprisonment of not less than three years and not more than seven years, and a fine of not less than one time and not more than five times the illegal gains. Paragraph 2: where a unit commits the crime in the preceding paragraph, the unit is fined and the persons directly in charge and other persons directly responsible are punished with fixed-term imprisonment of not more than three years or criminal detention. This topic verifies the elements, the two penalty tiers, the two fixed-term bounds, the illegal-gains multiple fine range and the unit-crime transference of Article 175.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 175; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “for the purpose of profiting from relending”, “obtains credit funds from a financial institution by deception”, “relends them to others at high interest”, “illegal gains”, “relatively large” and “huge” (including the specific amount standards), “unit” and “persons directly in charge and other persons directly responsible”; criminal detention; the discretion over fine amounts and the fine range for the unit; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Para. 1 elements**: for the purpose of profiting from relending ∧ obtains credit funds from a financial institution ∧ relends them to others at high interest ∧ illegal gains relatively large → elements established; the elements are negated if any requirement fails.
- **Two penalty tiers**: elements established ∧ illegal gains huge negated → basic tier (fixed-term imprisonment of not more than three years or criminal detention, and a fine of one to five times the illegal gains); elements established ∧ illegal gains huge established → aggravated tier (fixed-term imprisonment of not less than three years and not more than seven years, and a fine of one to five times the illegal gains); the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: the fixed-term part of not more than three years is 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model.
- **Aggravated tier fixed-term bounds**: not less than three years and not more than seven years is 36–84 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.
- **Fine multiple range**: both tiers carry a fine of one to five times the illegal gains: illegal gains × 1 ≤ fine ≤ illegal gains × 5 (inclusive, in integer fen); where illegal gains are 0 fen only a fine of 0 fen is established.
- **Para. 2 unit crime**: unit ∧ commits the crime in the preceding paragraph → the unit is fined and the persons directly in charge and other persons directly responsible are punished with fixed-term imprisonment of not more than three years or criminal detention.
- **Unit responsible persons fixed-term bounds**: the fixed-term part of “not more than three years” is 6–36 months; criminal detention is outside this model.

## Worked examples and edges

- Elements: all four requirements established → established; purpose negated → negated; obtaining credit funds negated → negated; relending at high interest negated → negated; illegal gains relatively large negated → negated; purpose undetermined with the rest established → undetermined; obtaining credit funds undetermined with the rest established → undetermined.
- Two tiers: [elements established, illegal gains huge negated] → basic tier established, aggravated tier negated; [elements established, illegal gains huge established] → basic tier negated, aggravated tier established; [elements negated, illegal gains huge established] → both tiers negated; [elements established, illegal gains huge undetermined] → basic tier undetermined, aggravated tier undetermined.
- Month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; aggravated tier 35 negated / 36 and 84 established / 85 negated; unit responsible persons 5 negated / 6 and 36 established / 37 negated.
- Fine multiple edges (illegal gains 10_000 fen): fine 9_999 fen negated / 10_000 fen established / 50_000 fen established / 50_001 fen negated; (illegal gains 0 fen): fine 0 fen established / 1 fen negated.
- Unit crime: [unit established, crime in the preceding paragraph established] → established; [unit negated, crime established] → negated; [unit established, crime negated] → negated; [unit undetermined, crime established] → undetermined.

## Questions for legal review

1. **“For the purpose of profiting from relending”**: the standard for proving the purpose.
2. **“Obtains credit funds from a financial institution by deception” and “relends them to others at high interest”**: the mode of obtaining, the interest threshold for “high interest” and the scope of “others”.
3. **“Illegal gains”, “relatively large” and “huge”**: the calculation basis of illegal gains and the specific amount standards (current judicial interpretation and prosecution standards).
4. **“One to five times the illegal gains”**: the boundary case where illegal gains are 0 fen and only a 0 fen fine is established, and whether Article 52 discretion applies in practice.
5. **Para. 2 unit crime**: the fine range for the unit and the application of “not more than three years” to the responsible persons.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 175 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HighInterestRelendingCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HighInterestRelendingCrime.lean --check-downstream --fail-on-survived`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第175条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-high-interest-relending.json`](../../../../data/semantic_coverage/criminal-high-interest-relending.json).
