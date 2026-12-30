# Holding or using counterfeit currency: elements, three penalty tiers, fixed-term bounds and fine ranges under Criminal Law Art. 172

[中文](../../../topics/criminal/criminal-holding-using-counterfeit-currency.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/HoldingUsingCounterfeitCurrencyCrime.lean) · [Mapping](../../mapping/criminal/criminal-holding-using-counterfeit-currency.md)

Article 172 of the Criminal Law provides: whoever knowingly holds or uses counterfeit currency, where the amount is relatively large, is punished with fixed-term imprisonment of not more than three years or criminal detention, and a fine, or a standalone fine, of 10,000 to 100,000 yuan; where the amount is huge, with fixed-term imprisonment of not less than three years and not more than ten years, and a fine of 20,000 to 200,000 yuan; where the amount is especially huge, with fixed-term imprisonment of not less than ten years, and a fine of 50,000 to 500,000 yuan or confiscation of property. This topic verifies the elements, the three penalty tiers, the fixed-term bounds and the three fine ranges of the crime.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 172; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “knowingly”, “counterfeit currency”, “holds”, “uses”, “amount relatively large”, “amount huge” and “amount especially huge” (including the specific amount standards); criminal detention; confiscation of property; the specific application of fines; the discretion over “in addition to or as a standalone fine”; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Elements**: knowingly holds or uses counterfeit currency (three-valued strong Kleene disjunction: established if either conduct is established, negated only if both are negated, otherwise undetermined) ∧ amount relatively large → elements established; the elements are negated if both conducts fail or the amount is not relatively large.
- **Three penalty tiers**: elements established ∧ huge and especially huge amounts both negated → basic tier; elements established ∧ huge amount established ∧ especially huge amount negated → huge tier; elements established ∧ especially huge amount established → especially huge tier; the three tiers are mutually exclusive (especially huge takes precedence over huge).
- **Basic tier fixed-term bounds**: not more than three years is 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model.
- **Huge tier fixed-term bounds**: not less than three years and not more than ten years is 36–120 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.
- **Especially huge tier fixed-term bounds**: not less than ten years is 120–180 months (Article 45 fifteen-year ceiling; Article 99 “not less than” inclusive); this tier has no life imprisonment; fines and confiscation are outside this model.
- **Basic tier fine range**: 10,000 to 100,000 yuan, i.e. 1_000_000 to 10_000_000 fen inclusive.
- **Huge tier fine range**: 20,000 to 200,000 yuan, i.e. 2_000_000 to 20_000_000 fen inclusive.
- **Especially huge tier fine range**: 50,000 to 500,000 yuan, i.e. 5_000_000 to 50_000_000 fen inclusive.

## Worked examples and edges

- Elements: only holding established with relatively large amount → established; only using established with relatively large amount → established; both negated → negated; holding established but relatively large amount negated → negated; holding undetermined with using negated while the amount is relatively large → undetermined; using undetermined with holding negated while the amount is relatively large → undetermined.
- Tiers: [elements established, huge negated, especially huge negated] → basic tier established; [elements established, huge established, especially huge negated] → huge tier established; [elements established, huge negated, especially huge established] → especially huge tier established; [elements established, huge established, especially huge established] → especially huge tier established, the others negated; [elements negated, huge established, especially huge established] → all three tiers negated; [elements established, huge undetermined, especially huge negated] → basic tier undetermined, huge tier undetermined, especially huge tier negated.
- Month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; huge tier 35 negated / 36 and 120 established / 121 negated; especially huge tier 119 negated / 120 and 180 established / 181 negated.
- Fine edges: basic tier 999_999 fen negated / 1_000_000 fen established / 10_000_000 fen established / 10_000_001 fen negated; huge tier 1_999_999 fen negated / 2_000_000 fen established / 20_000_000 fen established / 20_000_001 fen negated; especially huge tier 4_999_999 fen negated / 5_000_000 fen established / 50_000_000 fen established / 50_000_001 fen negated.

## Questions for legal review

1. **“Knowingly”**: the standard of proof that the person knew the currency was counterfeit.
2. **“Holds” and “uses”**: the boundary between holding and using, and the scope of “uses”.
3. **“Amount relatively large”, “amount huge”, “amount especially huge”**: specific amount standards (current judicial interpretation).
4. **No life imprisonment in the especially huge tier**: the difference from the penalty configuration in other articles of the same section (e.g. Articles 171 and 173).
5. **“In addition to or as a standalone fine” and “confiscation of property”**: the discretion over the basic-tier fine, and the relationship between fine and confiscation in the especially huge tier.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 172 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HoldingUsingCounterfeitCurrencyCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the three tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HoldingUsingCounterfeitCurrencyCrime.lean --check-downstream`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第172条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-holding-using-counterfeit-currency.json`](../../../../data/semantic_coverage/criminal-holding-using-counterfeit-currency.json).
