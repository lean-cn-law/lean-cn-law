## Criminal Law Art. 261: abandonment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`) addresses abandonment in Article 261. Articles 45 and 99 supply the ordinary month limits.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.AbandonmentCrime` · namespace `CnLaw.Semantics.CriminalAbandonment`.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 261 (objective conditions) | (elderly ∨ young ∨ ill ∨ other circumstance) ∧ unable to live independently ∧ duty of support ∧ refusal to provide support ∧ egregious circumstances → the modeled objective conditions are met. | `art261_abandonment_elements_iff`, `art261_abandonment_elements_negated_iff`, `art261_independent_living_negates`, `art261_abandonment_elements_edges` |
| Article 261 fixed-term bounds | The ordinary statutory range for fixed-term imprisonment is 6–60 months inclusive, applying the six-month minimum in Article 45 and the inclusive limit in Article 99. | `art261_fixed_term_bounds_iff`, `art261_fixed_term_bounds_negated_iff`, `art261_fixed_term_bounds_edges` |

**Outside this module**  The person’s ability to live independently, the legal basis of the duty of support, refusal and the gravity of the circumstances require separate findings. The duty holder’s ability to provide support, intent to abandon, age of criminal responsibility and capacity for criminal responsibility are outside the model. The check excludes criminal detention, public surveillance, the exceptions in Articles 50 and 69 referred to in Article 45, and adjustments such as mitigation under Article 63. It does not determine the sentence in an individual case.

**Interpretation**  We read “other” as referring to circumstances of the same kind. Inability to live independently therefore applies to all four categories. Under the alternative reading it applies only to the last category, so age or illness alone could satisfy the test for the person concerned. This choice remains open to review. The residual category requires no specific medical diagnosis.

**Verification**  Both models prove necessary and sufficient conditions for an established result and for a negated result. Any remaining cases are undetermined. A month count is a natural number, so the range check always has a definite result. The theorem `art261_independent_living_negates` gives a negated result whenever the person can live independently. The model makes no finding of criminal liability.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第261条.md`, `第045条.md` and `第099条.md`. National coverage entries are in [`data/semantic_coverage/criminal-abandonment.json`](../../../../data/semantic_coverage/criminal-abandonment.json).
