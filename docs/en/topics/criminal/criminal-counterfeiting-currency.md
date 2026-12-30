# Counterfeiting currency: elements, three special circumstances, two penalty tiers and fixed-term bounds under Criminal Law Art. 170

[中文](../../../topics/criminal/criminal-counterfeiting-currency.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CounterfeitingCurrencyCrime.lean) · [Mapping](../../mapping/criminal/criminal-counterfeiting-currency.md)

Article 170 of the Criminal Law provides: whoever counterfeits currency is punished with fixed-term imprisonment of not less than three years and not more than ten years, and a fine; in any of the following circumstances, with fixed-term imprisonment of not less than ten years or life imprisonment, and a fine or confiscation of property: (1) the person is a ringleader of a currency-counterfeiting group; (2) the amount of counterfeited currency is especially huge; (3) there are other especially serious circumstances. This topic verifies the elements, the three-valued disjunction of the three special circumstances, the two penalty tiers and the two fixed-term bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 170; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “counterfeits”, “currency”, “ringleader of a currency-counterfeiting group”, “especially huge amount” and “other especially serious circumstances” (including the specific amount standards); the specific application of life imprisonment, fines and confiscation of property (Article 170 provides “and a fine” without a statutory amount range); surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Elements**: counterfeits currency → elements established; not counterfeiting currency → negated.
- **Three special circumstances**: (1) ringleader of a currency-counterfeiting group, (2) especially huge amount of counterfeited currency, (3) other especially serious circumstances: established if any one is established (three-valued strong Kleene disjunction); negated if all three are negated; undetermined if one is undetermined and the rest are negated.
- **Two penalty tiers**: elements established ∧ all three special circumstances negated → basic tier (fixed-term imprisonment of not less than three years and not more than ten years, and a fine); elements established ∧ any special circumstance established → aggravated tier (fixed-term imprisonment of not less than ten years or life imprisonment, and a fine or confiscation of property); the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: not less than three years and not more than ten years is 36–120 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.
- **Aggravated tier fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not less than ten years or life imprisonment” is 120–180 months (Article 45 fifteen-year ceiling; Article 99 “not less than” inclusive); life imprisonment, fines and confiscation are outside this model.

## Worked examples and edges

- Elements: counterfeiting currency established → established; negated → negated; undetermined → undetermined.
- Three special circumstances: only ringleader established → established; only especially huge amount established → established; only other especially serious circumstances established → established; all three negated → negated; ringleader undetermined while the rest are negated → undetermined; other especially serious circumstances undetermined while the rest are negated → undetermined.
- Two tiers: [elements established, all three circumstances negated] → basic tier established, aggravated tier negated; [elements established, ringleader established] → basic tier negated, aggravated tier established; [elements established, especially huge amount established] → aggravated tier established; [elements established, other especially serious circumstances established] → aggravated tier established; [elements negated, all three circumstances established] → both tiers negated; [elements established, ringleader undetermined and the rest negated] → basic tier undetermined, aggravated tier undetermined.
- Month bounds: basic tier 35 negated / 36 and 120 established / 121 negated; aggravated tier 119 negated / 120 and 180 established / 181 negated.

## Questions for legal review

1. **“Counterfeits”**: the modes of counterfeiting currency and the standard for an attempt.
2. **“Currency”**: whether foreign currency, withdrawn currency and virtual currency are included.
3. **“Ringleader of a currency-counterfeiting group”**: the standards for a group and its ringleader.
4. **“Especially huge amount” and “other especially serious circumstances”**: the specific amount standards and the open-list boundary of “other especially serious circumstances” (current judicial interpretation).
5. **“And a fine” and “a fine or confiscation of property”**: how the fine is set when Article 170 provides no statutory amount range (Article 52), and the relationship between fine and confiscation in the aggravated tier.
6. **Life imprisonment**: the conditions for “fixed-term imprisonment of not less than ten years or life imprisonment”; this model verifies only the fixed-term part of 120–180 months.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 170 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CounterfeitingCurrencyCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CounterfeitingCurrencyCrime.lean --check-downstream --fail-on-survived`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第170条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-counterfeiting-currency.json`](../../../../data/semantic_coverage/criminal-counterfeiting-currency.json).
