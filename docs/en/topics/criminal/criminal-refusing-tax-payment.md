# Resisting tax payment: elements, two penalty tiers and fine range under Criminal Law Art. 202

[中文](../../../topics/criminal/criminal-refusing-tax-payment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/RefusingTaxPaymentCrime.lean) · [Mapping](../../mapping/criminal/criminal-refusing-tax-payment.md)

Article 202 of the Criminal Law provides: whoever, by violence or threat, refuses to pay tax payable is punished with fixed-term imprisonment of not more than three years or criminal detention, and a fine of one to five times the tax refused; where the circumstances are serious, with fixed-term imprisonment of not less than three years and not more than seven years, and a fine of one to five times the tax refused. This topic verifies the elements, the two penalty tiers, the fixed-term bounds and the fine range of the crime of resisting tax payment.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 202; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “violence or threat”, “refuses to pay tax payable” and “serious circumstances”; criminal detention; the specific fine amount; surrender, meritorious service, combined punishment for several crimes and sentencing discretion; Article 211's unit-crime referral does not list Article 202, so no unit-crime referral model is included.

## Boundaries proved by the model

- **Elements**: by violence or threat ∧ refuses to pay tax payable → elements of the crime of resisting tax payment established; the elements are negated if either fails.
- **Two penalty tiers**: elements established ∧ serious circumstances negated → fixed-term imprisonment of not more than three years or criminal detention, and a fine of one to five times the tax refused; elements established ∧ serious circumstances → fixed-term imprisonment of not less than three years and not more than seven years, and a fine of one to five times the tax refused; the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: not more than three years is 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model. A term of 36 months falls within both numerical ranges. When the elements are established, the applicable tier depends on an external finding of serious circumstances. If that finding is undetermined, both tiers remain undetermined. `art202_penalty_tiers_exclusive` proves that both tiers cannot hold at once.
- **Serious circumstances tier fixed-term bounds**: not less than three years and not more than seven years is 36–84 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.
- **Fine range**: tax refused must be positive; the fine is one to five times the tax refused (tax refused ≤ fine ≤ 5 × tax refused).

## Worked examples and edges

- Elements: by violence or threat and refuses to pay tax payable → established; by violence or threat negated → negated; refuses to pay negated → negated; by violence or threat undetermined while refuses to pay established → undetermined.
- Tiers: [elements established, serious circumstances negated] → basic tier established, serious tier negated; [elements established, serious circumstances established] → serious tier established, basic tier negated; [elements negated, serious circumstances established] → both tiers negated; [elements established, serious circumstances undetermined] → both tiers undetermined.
- Month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; serious tier 35 negated / 36 and 84 established / 85 negated.
- Fine edges: tax refused 0 and fine 0 → negated (base guard); with tax refused 10_000 fen, fine 9_999 fen negated / 10_000 fen established / 50_000 fen established / 50_001 fen negated.

## Questions for legal review

1. **“Violence or threat”**: the degree and forms of violence or threat, and the relationship with the crime of obstructing official duties.
2. **“Refuses to pay tax payable”**: the beginning and end of the resisting act and its relation to tax arrears and demand procedures.
3. **“Serious circumstances”**: the specific standard and its relation to amount and frequency.
4. **No unit liability under Article 202**: handling where a unit commits resisting tax payment, as Article 211 does not list Article 202.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 202 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RefusingTaxPaymentCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two penalty tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RefusingTaxPaymentCrime.lean --check-downstream`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第202条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-refusing-tax-payment.json`](../../../../data/semantic_coverage/criminal-refusing-tax-payment.json).
