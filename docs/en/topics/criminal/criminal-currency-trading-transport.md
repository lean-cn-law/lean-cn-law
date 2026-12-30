# Selling, purchasing or transporting counterfeit currency, and financial institution staff purchasing or exchanging counterfeit currency: elements, three penalty tiers, fixed-term bounds and fine ranges under Criminal Law Art. 171

[中文](../../../topics/criminal/criminal-currency-trading-transport.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SellingBuyingTransportingCurrencyCrime.lean) · [Mapping](../../mapping/criminal/criminal-currency-trading-transport.md)

Article 171 of the Criminal Law provides: whoever sells or purchases counterfeit currency, or knowingly transports counterfeit currency, where the amount is relatively large, is punished with fixed-term imprisonment of not more than three years or criminal detention, and a fine of 20,000 to 200,000 yuan; where the amount is huge, with fixed-term imprisonment of not less than three years and not more than ten years, and a fine of 50,000 to 500,000 yuan; where the amount is especially huge, with fixed-term imprisonment of not less than ten years or life imprisonment, and a fine of 50,000 to 500,000 yuan or confiscation of property. Staff of banks or other financial institutions who purchase counterfeit currency, or who avail themselves of their office to exchange counterfeit currency for currency, are punished with fixed-term imprisonment of not less than three years and not more than ten years, and a fine of 20,000 to 200,000 yuan; where the amount is huge or there are other serious circumstances, with fixed-term imprisonment of not less than ten years or life imprisonment, and a fine of 20,000 to 200,000 yuan or confiscation of property; where the circumstances are relatively minor, with fixed-term imprisonment of not more than three years or criminal detention, and a fine, or a standalone fine, of 10,000 to 100,000 yuan. Whoever counterfeits currency and also sells or transports the counterfeit currency is convicted and given a heavier punishment according to Article 170. This topic verifies paragraphs 1 and 2 (elements and penalties) and the paragraph 3 referral.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 171; supporting sources are Article 45 (term of fixed-term imprisonment), Article 99 (above, below and within include the number itself) and Article 170 (paragraph 3 referral).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “sells”, “purchases”, “knowingly”, “transports”, “counterfeit currency”, “staff of banks or other financial institutions”, “avails themselves of their office”, “amount relatively large”, “amount huge”, “amount especially huge”, “other serious circumstances”, “relatively minor circumstances” and “counterfeits currency” (including the specific amount standards); criminal detention; life imprisonment; confiscation of property; the specific application of fines; the extent of the heavier punishment; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: sells or purchases counterfeit currency, or knowingly transports counterfeit currency (three-valued strong Kleene disjunction: established if any conduct is established, negated only if all three are negated, otherwise undetermined) ∧ amount relatively large → elements established; the elements are negated if all three conducts fail or the amount is not relatively large.
- **Paragraph 1 three penalty tiers**: elements established ∧ huge and especially huge amounts both negated → basic tier; elements established ∧ huge amount established ∧ especially huge amount negated → huge tier; elements established ∧ especially huge amount established → especially huge tier; the three tiers are mutually exclusive.
- **Paragraph 1 fixed-term bounds**: basic 6–36 months, huge 36–120 months, especially huge fixed-term part 120–180 months (Articles 45 and 99).
- **Paragraph 1 fines**: basic 20,000 to 200,000 yuan (2_000_000–20_000_000 fen); huge and especially huge 50,000 to 500,000 yuan (5_000_000–50_000_000 fen).
- **Paragraph 2 elements**: staff of banks or other financial institutions ∧ (purchases counterfeit currency ∨ avails themselves of their office to exchange counterfeit currency for currency).
- **Paragraph 2 three penalty tiers**: elements established ∧ relatively minor circumstances and huge amount or other serious circumstances both negated → basic tier; elements established ∧ relatively minor circumstances established ∧ huge amount or other serious circumstances negated → relatively minor tier; elements established ∧ huge amount or other serious circumstances established → aggravated tier; mutually exclusive (aggravated takes precedence, then relatively minor).
- **Paragraph 2 fixed-term bounds**: basic 36–120 months, relatively minor 6–36 months, aggravated fixed-term part 120–180 months (Articles 45 and 99).
- **Paragraph 2 fines**: basic and aggravated 20,000 to 200,000 yuan (2_000_000–20_000_000 fen); relatively minor 10,000 to 100,000 yuan (1_000_000–10_000_000 fen).
- **Paragraph 3 referral**: counterfeits currency and also sells or transports the counterfeit currency → convicted and given a heavier punishment according to Article 170.

## Worked examples and edges

- Paragraph 1 elements: only selling established with relatively large amount → established; only purchasing established with relatively large amount → established; only knowingly transporting established with relatively large amount → established; all three negated → negated; selling established but relatively large amount negated → negated; selling undetermined with the other two negated while the amount is relatively large → undetermined.
- Paragraph 1 tiers and month bounds: basic 5 negated / 6 and 36 established / 37 negated; huge 35 negated / 36 and 120 established / 121 negated; especially huge 119 negated / 120 and 180 established / 181 negated. Fine edges: basic 1_999_999 fen negated / 2_000_000 fen established / 20_000_000 fen established / 20_000_001 fen negated; huge and especially huge 4_999_999 fen negated / 5_000_000 fen established / 50_000_000 fen established / 50_000_001 fen negated.
- Paragraph 2 elements: subject and conduct both established → established; subject negated → negated; conduct negated → negated; subject undetermined while conduct established → undetermined.
- Paragraph 2 tiers and month bounds: [relatively minor negated, serious circumstances negated] → basic tier established; [relatively minor established, serious circumstances negated] → relatively minor tier established; [relatively minor negated, serious circumstances established] → aggravated tier established; [relatively minor established, serious circumstances established] → aggravated tier established, the others negated; [elements negated] → all three tiers negated. Basic 35 negated / 36 and 120 established / 121 negated; relatively minor 5 negated / 6 and 36 established / 37 negated; aggravated 119 negated / 120 and 180 established / 181 negated. Fine edges: basic and aggravated 1_999_999 fen negated / 2_000_000 fen established / 20_000_000 fen established / 20_000_001 fen negated; relatively minor 999_999 fen negated / 1_000_000 fen established / 10_000_000 fen established / 10_000_001 fen negated.
- Paragraph 3 referral: established → referral established; negated → negated; undetermined → undetermined.

## Questions for legal review

1. **“Knowingly transports counterfeit currency”**: the content of knowledge and the standard of proof.
2. **“Staff of banks or other financial institutions”**: the scope of the subject and the treatment of concurrence between paragraph 2 and paragraph 1.
3. **“Amount relatively large”, “amount huge”, “amount especially huge”, “other serious circumstances”**: specific amount and circumstance standards (current judicial interpretation).
4. **Coexistence of “relatively minor circumstances” and “huge amount or other serious circumstances”**: the statute does not state the order of application; this model gives priority to the aggravated tier.
5. **Paragraph 3 “heavier punishment”**: the interaction with the penalty tiers of Article 170 and its extent.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 171 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SellingBuyingTransportingCurrencyCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the three tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SellingBuyingTransportingCurrencyCrime.lean --check-downstream`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第171条.md`, `第170条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-currency-trading-transport.json`](../../../../data/semantic_coverage/criminal-currency-trading-transport.json).
