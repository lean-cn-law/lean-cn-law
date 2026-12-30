# Abandonment: elements and fixed-term bounds under Criminal Law Art. 261

[中文](../../../topics/criminal/criminal-abandonment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbandonmentCrime.lean) · [Mapping](../../mapping/criminal/criminal-abandonment.md)

Article 261 concerns the refusal to support a person to whom support is owed in egregious circumstances. It lists old age, youth, illness and other circumstances involving inability to live independently. The penalties are up to five years of fixed-term imprisonment, criminal detention or public surveillance.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 261. Supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- We read “other” as referring to circumstances of the same kind. Inability to live independently therefore applies to all four categories. Under the alternative reading it applies only to the last category, so age or illness alone could satisfy the test for the person concerned. This choice remains open to review. The residual category requires no specific medical diagnosis.
- **Outside the model**  The person’s ability to live independently, the legal basis of the duty of support, refusal and the gravity of the circumstances require separate findings. The duty holder’s ability to provide support, intent to abandon, age of criminal responsibility and capacity for criminal responsibility are outside the model.

## Boundaries proved by the model

- The objective conditions checked under Article 261 are (elderly ∨ young ∨ ill ∨ other circumstance) ∧ unable to live independently ∧ duty of support ∧ refusal to provide support ∧ egregious circumstances.
- The ordinary statutory range for fixed-term imprisonment is 6–60 months inclusive, applying the six-month minimum in Article 45 and the inclusive limit in Article 99. The check excludes criminal detention, public surveillance, the exceptions in Articles 50 and 69 referred to in Article 45, and adjustments such as mitigation under Article 63. It does not determine the sentence in an individual case.

## Examples and boundaries

- Assume a duty of support, refusal and egregious circumstances. If the elderly or ill person can live independently, the result is negated. If that ability is unknown, the result is undetermined. If inability is established, any of the four categories suffices, including the residual category. A negated duty or refusal or a finding that the circumstances are not egregious rules out the conjunction even if ability is unknown.
- The ordinary range includes 6 and 60 months and excludes 5 and 61 months.

## Questions for legal review

1. What evidence establishes inability to live independently, and how does that inquiry differ from assessing daily self-care?
2. What creates the duty, and how should the ability to provide support be distinguished from refusal?
3. When are the circumstances egregious, and how should cases involving injury or death be assessed?

## Scope and verification

- Both models prove necessary and sufficient conditions for an established result and for a negated result. Any remaining cases are undetermined. A month count is a natural number, so the range check always has a definite result.
- The theorem `art261_independent_living_negates` gives a negated result whenever the person can live independently. The model makes no finding of criminal liability.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbandonmentCrime`
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbandonmentCrime.lean --check-downstream`
