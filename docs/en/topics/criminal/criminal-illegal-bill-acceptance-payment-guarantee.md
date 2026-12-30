# Accepting, paying or guaranteeing an illegal bill: elements, two penalty tiers, two fixed-term bounds and unit-crime referral under Criminal Law Art. 189

[中文](../../../topics/criminal/criminal-illegal-bill-acceptance-payment-guarantee.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalBillAcceptancePaymentGuaranteeCrime.lean) · [Mapping](../../mapping/criminal/criminal-illegal-bill-acceptance-payment-guarantee.md)

Article 189 of the Criminal Law provides: where a member of staff of a bank or other financial institution, in bill business, accepts, pays or guarantees a bill that violates the provisions of the Negotiable Instruments Law, thereby causing major losses, the person is punished with fixed-term imprisonment of not more than five years or criminal detention; where especially major losses are caused, the person is punished with fixed-term imprisonment of not less than five years. Where a unit commits the crime of the preceding paragraph, the unit is fined, and the persons directly in charge and other persons directly responsible are punished according to the preceding paragraph. This topic verifies the elements, two penalty tiers, two fixed-term bounds and the paragraph 2 unit-crime referral.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 189; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “member of staff of a bank or other financial institution”, “in bill business”, “a bill that violates the provisions of the Negotiable Instruments Law”, “accepts”, “pays”, “guarantees”, “major losses”, “especially major losses”, “unit” and “persons directly in charge and other persons directly responsible”; criminal detention; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Elements**: member of staff of a bank or other financial institution ∧ in bill business ∧ bill violates the Negotiable Instruments Law ∧ (accepts ∨ pays ∨ guarantees) ∧ major losses caused → elements established; the elements are negated if the subject, the bill-business context, the bill's illegality, any of the three acts or the major-loss requirement fails.
- **Two penalty tiers**: elements established ∧ especially major losses negated → basic tier (fixed-term imprisonment of not more than five years or criminal detention); elements established ∧ especially major losses → aggravated tier (fixed-term imprisonment of not less than five years); the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not more than five years or criminal detention” is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention is outside this model.
- **Aggravated tier fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not less than five years” is 60–180 months (Article 99 “not less than” inclusive; Article 45 fifteen-year ceiling).
- **Unit-crime referral**: unit ∧ commits the crime of paragraph 1 of Article 189 → paragraph 2 is established (the unit is fined, and the persons directly in charge and other persons directly responsible are punished according to the preceding paragraph).

## Worked examples and edges

- Elements: only accepts established → established; only pays established → established; only guarantees established → established; subject negated → negated; in bill business negated → negated; bill violates the law negated → negated; all three acts negated → negated; major losses negated → negated; subject undetermined with the rest established → undetermined; accepts undetermined with the other acts negated → undetermined; pays undetermined with the other acts negated → undetermined; guarantees undetermined with the other acts negated and major losses negated → negated.
- Tiers: [elements established, especially major losses negated] → basic established, aggravated negated; [established, especially major losses established] → basic negated, aggravated established; [elements negated, especially major losses established] → both negated; [elements negated, especially major losses negated] → both negated; [established, especially major losses undetermined] → basic undetermined, aggravated undetermined; [elements undetermined, especially major losses negated] → basic undetermined, aggravated negated.
- Month bounds: basic 5 negated / 6 and 60 established / 61 negated; aggravated 59 negated / 60 and 180 established / 181 negated.
- Unit crime: [unit established, crime of preceding paragraph established] → established; [established, negated] → negated; [negated, established] → negated; [unit undetermined, crime established] → undetermined; [unit established, crime undetermined] → undetermined.

## Questions for legal review

1. **“Member of staff of a bank or other financial institution”**: the scope of banks and other financial institutions, and the determination of staff status.
2. **“In bill business”**: the business scope of bill business and its correspondence with “acceptance, payment or guarantee”.
3. **“A bill that violates the provisions of the Negotiable Instruments Law”**: how defects, invalidity and defences under the Negotiable Instruments Law are defined, and whether formally lawful but substantively irregular bills are covered.
4. **“Major losses” and “especially major losses”**: the specific loss standards, calculation basis and causation (current judicial interpretation and prosecution standards).
5. **“Not more than five years”, “not less than five years” and unit crime**: the application of Article 99 “above/below include the number itself”; criminal detention and sentencing discretion; the determination of “unit” and “persons directly in charge and other persons directly responsible”.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 189 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalBillAcceptancePaymentGuaranteeCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalBillAcceptancePaymentGuaranteeCrime.lean --check-downstream --fail-on-survived`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第189条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-illegal-bill-acceptance-payment-guarantee.json`](../../../../data/semantic_coverage/criminal-illegal-bill-acceptance-payment-guarantee.json).
