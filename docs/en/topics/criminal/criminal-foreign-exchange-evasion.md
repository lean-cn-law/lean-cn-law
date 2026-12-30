# Evasion of foreign exchange: elements, two penalty tiers, responsible persons' fixed-term bounds and percentage fine on the unit under Criminal Law Art. 190

[中文](../../../topics/criminal/criminal-foreign-exchange-evasion.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ForeignExchangeEvasionCrime.lean) · [Mapping](../../mapping/criminal/criminal-foreign-exchange-evasion.md)

Article 190 of the Criminal Law provides: where a company, enterprise or other unit, in violation of State regulations, deposits foreign exchange abroad without authorization, or illegally transfers domestic foreign exchange abroad, and the amount is relatively large, a fine of not less than five percent and not more than thirty percent of the amount of evaded foreign exchange is imposed on the unit, and the persons directly in charge and other persons directly responsible are punished with fixed-term imprisonment of not more than five years or criminal detention; where the amount is huge or there are other serious circumstances, a fine of not less than five percent and not more than thirty percent of the amount of evaded foreign exchange is imposed on the unit, and the persons directly in charge and other persons directly responsible are punished with fixed-term imprisonment of not less than five years. This topic verifies the elements, two penalty tiers, responsible persons' fixed-term bounds and the percentage fine range on the unit.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 190; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “company, enterprise or other unit”, “in violation of State regulations”, “deposits foreign exchange abroad without authorization”, “illegally transfers domestic foreign exchange abroad”, “amount relatively large”, “amount huge”, “other serious circumstances”, “amount of evaded foreign exchange” and “persons directly in charge and other persons directly responsible” (including the specific amount standards); criminal detention; the discretion over fine amounts; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Elements**: company, enterprise or other unit ∧ violates State regulations ∧ (deposits foreign exchange abroad without authorization ∨ illegally transfers domestic foreign exchange abroad) ∧ amount relatively large → elements established; the elements are negated if the subject, violation, evasion act or amount requirement fails.
- **Two penalty tiers**: elements established ∧ amount huge negated ∧ other serious circumstances negated → basic tier (fine of 5%–30% of the evaded foreign exchange on the unit, and responsible persons punished with fixed-term imprisonment of not more than five years or criminal detention); elements established ∧ (amount huge ∨ other serious circumstances) → aggravated tier (fine of 5%–30% of the evaded foreign exchange on the unit, and responsible persons punished with fixed-term imprisonment of not less than five years); the two tiers are mutually exclusive.
- **Basic tier responsible persons fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not more than five years or criminal detention” is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention is outside this model.
- **Aggravated tier responsible persons fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not less than five years” is 60–180 months (Article 99 “not less than” inclusive; Article 45 fifteen-year ceiling).
- **Unit fine range**: not less than five percent and not more than thirty percent of the evaded foreign exchange, i.e. evaded foreign exchange ≤ 20 × fine ∧ 10 × fine ≤ 3 × evaded foreign exchange (inclusive, verified by exact integer-fen cross-multiplication); where the evaded foreign exchange is 0 fen only a fine of 0 fen is established; both tiers share this range.

## Worked examples and edges

- Elements: only deposits foreign exchange abroad without authorization established → established; only illegally transfers domestic foreign exchange abroad established → established; subject negated → negated; violates State regulations negated → negated; both evasion acts negated → negated; amount relatively large negated → negated; subject undetermined with the rest established → undetermined; deposits abroad undetermined with illegal transfer negated → undetermined; deposits abroad established, illegal transfer negated, amount relatively large undetermined → undetermined.
- Tiers: [elements established, amount huge negated, other serious circumstances negated] → basic established, aggravated negated; [established, amount huge established, other serious circumstances negated] → basic negated, aggravated established; [established, amount huge negated, other serious circumstances established] → basic negated, aggravated established; [established, amount huge established, other serious circumstances established] → basic negated, aggravated established; [elements negated, amount huge and other serious circumstances established] → both negated; [established, amount huge undetermined, other serious circumstances negated] → basic undetermined, aggravated undetermined.
- Month bounds: basic 5 negated / 6 and 60 established / 61 negated; aggravated 59 negated / 60 and 180 established / 181 negated.
- Fine edges (evaded foreign exchange 100,000 fen): fine 4,999 fen negated / 5,000 fen established (5%) / 30,000 fen established (30%) / 30,001 fen negated; (evaded foreign exchange 0 fen): fine 0 fen established / 1 fen negated; (evaded foreign exchange 4 fen): fine 1 fen established; (evaded foreign exchange 3 fen): fine 1 fen negated.

## Questions for legal review

1. **“Company, enterprise or other unit”**: the specific scope of the unit subject (including whether organs, public institutions, social organizations, etc. are covered).
2. **“In violation of State regulations” and the two evasion acts**: the scope of “in violation of State regulations” and the determination and boundary of “deposits foreign exchange abroad without authorization” and “illegally transfers domestic foreign exchange abroad”.
3. **“Amount relatively large”, “amount huge” and “other serious circumstances”**: the specific amount and circumstance standards and calculation basis (current judicial interpretation and prosecution standards).
4. **“Not less than five percent and not more than thirty percent of the evaded foreign exchange”**: the calculation basis of the evaded foreign exchange, the rounding boundary of fines in integer fen for very small amounts (e.g., no positive integer fine when the evaded foreign exchange is 3 fen or less) and the discretion over fines.
5. **Sentencing of responsible persons**: the determination of “persons directly in charge and other persons directly responsible” and the application of the two fixed-term tiers.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 190 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForeignExchangeEvasionCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForeignExchangeEvasionCrime.lean --check-downstream --fail-on-survived`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第190条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-foreign-exchange-evasion.json`](../../../../data/semantic_coverage/criminal-foreign-exchange-evasion.json).
