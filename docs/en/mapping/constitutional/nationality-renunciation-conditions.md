## Nationality Law Art. 10: conditions for Chinese citizens to renounce PRC nationality

The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10), Article 10: a Chinese citizen with one of the following conditions may renounce PRC nationality upon application and approval: (1) close relative of a foreigner; (2) settled abroad; (3) other legitimate reasons.

Module `CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions`, namespace `CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions`. Distinct from the existing `Nationality` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 10 (renunciation) | Chinese citizen ∧ one of the three conditions ∧ application approved → Article 10 satisfied. | `art10_renunciation_conditions_iff`, `art10_renunciation_conditions_negated_iff`, `art10_renunciation_conditions_edges` |

**Outside this module.** The assessment of Chinese citizen status, conditions (relative/settled/other) and approval — all determined by external norms or facts.

**Scope note.** Article 10 is a three-way conjunction; the three conditions are evaluated as “any one”. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_005/articles/第010条.md`; national coverage entries are in [`data/semantic_coverage/nationality-renunciation-conditions.json`](../../../../data/semantic_coverage/nationality-renunciation-conditions.json).
