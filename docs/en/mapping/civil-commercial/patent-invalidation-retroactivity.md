## Patent Law Art. 47: Retroactive Effect of Patent Invalidation and Restitution

Article 47 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) has three paragraphs: an invalidated patent is deemed never to have existed; invalidation decisions have no retroactive effect on executed judgments/mediation documents, performed dispute decisions, and performed licence/assignment contracts, except compensation for losses caused by patentee bad faith; and where not returning damages, royalties or assignment fees obviously violates fairness, all or part must be returned.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationRetroactivity`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationRetroactivity`. It does not duplicate existing `PatentInvalidation` or `PatentInvalidationProcedure` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 47 para. 1 | Where the patent is declared invalid, it is deemed never to have existed; no invalidation is treated as not triggered. | `art47_paragraph1_iff`, `art47_paragraph1_negated_iff`, `art47_paragraph1_edges` |
| Art. 47 para. 2 (no retroactivity) | No retroactive effect on executed judgments/mediation ∧ performed dispute decisions ∧ performed licence/assignment contracts → requirement holds. | `art47_paragraph2_no_retroactivity_iff`, `art47_paragraph2_no_retroactivity_negated_iff`, `art47_paragraph2_no_retroactivity_edges` |
| Art. 47 para. 2 (bad faith) | Where patentee bad faith causes loss, compensation must be given; no bad-faith loss is treated as not triggered. | `art47_paragraph2_bad_faith_iff`, `art47_paragraph2_bad_faith_negated_iff`, `art47_paragraph2_bad_faith_edges` |
| Art. 47 para. 3 | Where not returning damages, royalties or assignment fees obviously violates fairness, all or part must be returned; no violation is treated as not triggered. | `art47_paragraph3_iff`, `art47_paragraph3_negated_iff`, `art47_paragraph3_edges` |

**Not included.** Determination of invalidation, bad faith, loss, fairness and restitution scope is left to external facts or authoritative interpretation.

**Usage note.** Paragraph 1, the para. 2 proviso and paragraph 3 use the conditional norm `condition.not.or consequence`; the para. 2 first sentence uses strong Kleene conjunction. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationRetroactivity`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentInvalidationRetroactivity.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第047条.md`; national coverage registration is in [`data/semantic_coverage/patent-invalidation-retroactivity.json`](../../../../data/semantic_coverage/patent-invalidation-retroactivity.json).
