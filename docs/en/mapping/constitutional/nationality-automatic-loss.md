## Nationality Law Art. 9: automatic loss of PRC nationality upon voluntary acquisition of foreign nationality

The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10), Article 9: a Chinese citizen settled abroad who voluntarily joins or acquires foreign nationality automatically loses PRC nationality.

Module `CnLaw.Semantics.Constitutional.PublicOffice.NationalityAutomaticLoss`, namespace `CnLaw.Semantics.Constitutional.PublicOffice.NationalityAutomaticLoss`. Distinct from the existing `Nationality` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 9 (automatic loss) | Chinese citizen settled abroad ∧ voluntarily acquires foreign nationality ∧ automatically loses PRC nationality → Article 9 satisfied. | `art9_nationality_automatic_loss_iff`, `art9_nationality_automatic_loss_negated_iff`, `art9_nationality_automatic_loss_edges` |

**Outside this module.** The assessment of settlement abroad, voluntary acquisition of foreign nationality and automatic loss — all determined by external norms or facts.

**Scope note.** Article 9 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityAutomaticLoss`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityAutomaticLoss.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_005/articles/第009条.md`; national coverage entries are in [`data/semantic_coverage/nationality-automatic-loss.json`](../../../../data/semantic_coverage/nationality-automatic-loss.json).
