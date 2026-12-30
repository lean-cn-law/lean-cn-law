# Fraud using forged or altered treasury bonds or other state-issued negotiable securities: elements, three penalty tiers, fixed-term bounds and fine ranges under Criminal Law Art. 197

[中文](../../../topics/criminal/criminal-forged-treasury-securities-fraud.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ForgedTreasurySecuritiesFraudCrime.lean) · [Mapping](../../mapping/criminal/criminal-forged-treasury-securities-fraud.md)

Article 197 of the Criminal Law provides: whoever uses forged or altered treasury bonds or other state-issued negotiable securities to carry out fraudulent activities, where the amount is relatively large, is punished with fixed-term imprisonment of not more than five years or criminal detention, and a fine of 20,000 to 200,000 yuan; where the amount is huge or there are other serious circumstances, with fixed-term imprisonment of not less than five years and not more than ten years, and a fine of 50,000 to 500,000 yuan; where the amount is especially huge or there are other especially serious circumstances, with fixed-term imprisonment of not less than ten years or life imprisonment, and a fine of 50,000 to 500,000 yuan or confiscation of property. This topic verifies the elements, the three penalty tiers, the fixed-term bounds and the fine ranges of the crime.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 197; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “forged or altered treasury bonds or other state-issued negotiable securities”, “carries out fraudulent activities”, “amount relatively large”, “amount huge or other serious circumstances” and “amount especially huge or other especially serious circumstances” (including the specific amount standards); criminal detention; life imprisonment; confiscation of property; the specific application of fines; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Elements**: uses forged or altered treasury bonds or other state-issued negotiable securities ∧ carries out fraudulent activities ∧ amount relatively large → elements established; the elements are negated if any of the three fails.
- **Three penalty tiers**: elements established ∧ serious and especially serious circumstances both negated → basic tier; elements established ∧ serious circumstances established ∧ especially serious circumstances negated → serious tier; elements established ∧ especially serious circumstances established → especially serious tier; the three tiers are mutually exclusive (especially serious takes precedence over serious).
- **Basic tier fixed-term bounds**: not more than five years is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model.
- **Serious tier fixed-term bounds**: not less than five years and not more than ten years is 60–120 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.
- **Especially serious tier fixed-term bounds**: the fixed-term part of not less than ten years or life imprisonment is 120–180 months (Article 45 fifteen-year ceiling; Article 99 “not less than” inclusive); life imprisonment, fines and confiscation are outside this model.
- **Basic tier fine range**: 20,000 to 200,000 yuan, i.e. 2_000_000 to 20_000_000 fen inclusive.
- **Serious and especially serious tier fine range**: 50,000 to 500,000 yuan, i.e. 5_000_000 to 50_000_000 fen inclusive.

## Worked examples and edges

- Elements: all three established → established; uses forged securities negated → negated; fraudulent activities negated → negated; amount relatively large negated → negated; uses forged securities undetermined while the other two are established → undetermined.
- Tiers: [elements established, serious negated, especially serious negated] → basic tier established; [elements established, serious established, especially serious negated] → serious tier established; [elements established, serious negated, especially serious established] → especially serious tier established; [elements established, serious established, especially serious established] → especially serious tier established, the others negated; [elements negated, serious established, especially serious established] → all three tiers negated; [elements established, serious undetermined, especially serious negated] → basic tier undetermined, serious tier undetermined, especially serious tier negated.
- Month bounds: basic tier 5 negated / 6 and 60 established / 61 negated; serious tier 59 negated / 60 and 120 established / 121 negated; especially serious tier 119 negated / 120 and 180 established / 181 negated.
- Fine edges: basic tier 1_999_999 fen negated / 2_000_000 fen established / 20_000_000 fen established / 20_000_001 fen negated; serious and especially serious tier 4_999_999 fen negated / 5_000_000 fen established / 50_000_000 fen established / 50_000_001 fen negated.

## Questions for legal review

1. **“Forged or altered treasury bonds or other state-issued negotiable securities”**: scope and boundary with other negotiable securities.
2. **“Amount relatively large”, “amount huge or other serious circumstances”, “amount especially huge or other especially serious circumstances”**: specific amount and circumstance standards (current judicial interpretation).
3. **“Especially serious takes precedence over serious”**: tier selection where especially huge amount and serious circumstances coexist.
4. **“Confiscation of property”**: the relationship between fine and confiscation in the especially serious tier, and its exclusion from this model.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 197 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForgedTreasurySecuritiesFraudCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the three penalty tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForgedTreasurySecuritiesFraudCrime.lean --check-downstream`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第197条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-forged-treasury-securities-fraud.json`](../../../../data/semantic_coverage/criminal-forged-treasury-securities-fraud.json).
