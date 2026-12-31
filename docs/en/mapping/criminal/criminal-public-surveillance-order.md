## Criminal Law Art. 38: term of public surveillance, prohibition orders and community correction

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 38: the term of public surveillance is three months or more but two years or less. When sentencing to public surveillance, the court may, in the light of the circumstances of the crime, concurrently prohibit the offender during the execution period from engaging in specified activities, entering specified areas or places, or contacting specified persons. Public surveillance offenders are subject to community correction according to law. Violation of a prohibition order under paragraph 2 is punished by the public security organ under the Public Security Administration Punishments Law. Article 99 (above, below and within include the number itself) supports the term bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceOrderCrime` · namespace `CnLaw.Semantics.CriminalPublicSurveillanceOrder`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 38 para. 1 (term) | Public surveillance term must be between 3 and 24 months (three months or more to two years or less, inclusive, Article 99). | `art38_term_bounds_iff`, `art38_term_bounds_negated_iff`, `art38_term_bounds_edges` |
| Article 38 para. 2 (prohibition order) | Sentenced to public surveillance ∧ in light of crime circumstances → may concurrently prohibit specified activities, areas/places, or persons. | `art38_prohibition_order_iff`, `art38_prohibition_order_negated_iff`, `art38_prohibition_order_edges` |
| Article 38 para. 3 (community correction) | Offender sentenced to public surveillance → community correction according to law. | `art38_community_correction_iff`, `art38_community_correction_negated_iff`, `art38_community_correction_edges` |
| Article 38 para. 4 (violation penalty) | Violates a para. 2 prohibition order → punished by the public security organ under the Public Security Administration Punishments Law. | `art38_prohibition_violation_penalty_iff`, `art38_prohibition_violation_penalty_negated_iff`, `art38_prohibition_violation_penalty_edges` |

**Outside this module.** The assessment of “in light of the circumstances of the crime”, “specified activities, areas or places, or persons” and “violation of a prohibition order under paragraph 2”; division of duties among executing authorities; specific linkage with the Public Security Administration Punishments Law — all determined by external norms or facts.

**Scope note.** The para. 1 term bounds follow Article 99 (3–24 months); the para. 2 prohibition order is a two-way conjunction (discretionary “may”); paras. 3 and 4 are single-condition applicability rules. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceOrderCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceOrderCrime.lean --check-downstream` (23 candidates: 23 valid, 0 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第038条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-public-surveillance-order.json`](../../../../data/semantic_coverage/criminal-public-surveillance-order.json).
