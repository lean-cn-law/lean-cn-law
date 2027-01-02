## Community Corrections Law Art. 24: targeted correction plans, classified management and individualized correction

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 24: based on the content of the judgment and the subject's gender, age, psychological characteristics, health status, cause of crime, type of crime, circumstances of crime, remorse, etc., community correction institutions shall formulate targeted correction plans and realize classified management and individualized correction. Correction plans shall be adjusted accordingly based on the subject's performance and other circumstances.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionPlan`, namespace `CnLaw.Semantics.CommunityCorrections.CorrectionPlan`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 24 sentence 1 (targeted correction plan) | Based on judgment and subject circumstances ∧ formulates targeted plan ∧ realizes classified and individualized correction → satisfied. | `art24_correction_plan_iff`, `art24_correction_plan_negated_iff`, `art24_correction_plan_edges` |
| Article 24 sentence 2 (plan adjustment) | Based on subject performance and circumstances ∧ adjusts plan accordingly → satisfied. | `art24_plan_adjustment_iff`, `art24_plan_adjustment_negated_iff`, `art24_plan_adjustment_edges` |

**Outside this module.** The assessment of “content of judgment and other circumstances”, “targeted correction plan”, “classified management and individualized correction”, “subject performance and other circumstances” — all determined by external norms or facts.

**Scope note.** Sentence 1 of Article 24 is a three-way conjunction; sentence 2 is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionPlan`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionPlan.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第024条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-correction-plan.json`](../../../../data/semantic_coverage/community-corrections-correction-plan.json).
