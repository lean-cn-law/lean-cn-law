## Nationality Law Art. 7: conditions for foreigners to join PRC nationality

The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10), Article 7: foreigners or stateless persons who are willing to comply with the Constitution and laws of China and have one of the following conditions may join PRC nationality upon application and approval: (1) close relative of a Chinese; (2) settled in China; (3) other legitimate reasons.

Module `CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions`, namespace `CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions`. Distinct from the existing `Nationality` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 7 (naturalization) | Foreigner/stateless person ∧ willing to comply with Constitution/laws ∧ one of three conditions ∧ application approved → Article 7 satisfied. | `art7_naturalization_conditions_iff`, `art7_naturalization_conditions_negated_iff`, `art7_naturalization_conditions_edges` |

**Outside this module.** The assessment of foreigner status, willingness, conditions (relative/settled/other) and approval — all determined by external norms or facts.

**Scope note.** Article 7 is a four-way conjunction; the three conditions are evaluated as “any one”. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_005/articles/第007条.md`; national coverage entries are in [`data/semantic_coverage/nationality-naturalization-conditions.json`](../../../../data/semantic_coverage/nationality-naturalization-conditions.json).
