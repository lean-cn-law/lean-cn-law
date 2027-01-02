## Nationality Law Art. 11: effect of renouncing PRC nationality

The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10), Article 11: upon approval of an application to renounce PRC nationality, the applicant immediately loses PRC nationality.

Module `CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationEffect`, namespace `CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationEffect`. Distinct from the existing `Nationality` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 11 (effect) | Renunciation approved ∧ immediately loses PRC nationality → Article 11 satisfied. | `art11_renunciation_effect_iff`, `art11_renunciation_effect_negated_iff`, `art11_renunciation_effect_edges` |

**Outside this module.** The assessment of renunciation approval and immediate loss of nationality — all determined by external norms or facts.

**Scope note.** Article 11 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationEffect`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationEffect.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_005/articles/第011条.md`; national coverage entries are in [`data/semantic_coverage/nationality-renunciation-effect.json`](../../../../data/semantic_coverage/nationality-renunciation-effect.json).
