## Firearms Control Law Arts. 46–50: Definition, Special Management and Supplementary Provisions (Thematic Batch)

This batch covers Art. 46 definition of firearms (three elements), Art. 47 air rifle allocation and three categories of management measures (3 paragraphs), Art. 48 scope of major components and ammunition, Art. 49 authority to formulate firearm management certificates, and Art. 50 effective date 1996-10-01. With this batch the Firearms Control Law reaches 50/50 articles covered by open PRs.

Module `CnLaw.Semantics.Administrative.FirearmsControl.FinalProvisions`, same namespace. It does not duplicate existing `FirearmsControl.*` modules or the first three batches.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 46 | Powered by gunpowder or compressed gas etc. ∧ fires metal projectiles or other substances through a tubular device ∧ sufficient to cause injury/death or loss of consciousness → is a firearm under this Law; incomplete elements mean not triggered. | `art46_iff`, `art46_negated_iff`, `art46_edges` |
| Art. 47(1) | For recreational activities ∧ air rifle caliber ≤ 4.5 mm (exact Nat tenths of mm ≤ 45, boundaries 44/45/46) → may equip; additionally specific measures must be formulated by the State Council public security department; both must hold. | `art47_paragraph1_iff`, `art47_paragraph1_negated_iff`, `art47_paragraph1_edges` |
| Art. 47(2) | Measures for film/TV prop firearms formulated by the State Council public security department ∧ jointly with the State Council radio/film/TV administrative department → holds. | `art47_paragraph2_iff`, `art47_paragraph2_negated_iff`, `art47_paragraph2_edges` |
| Art. 47(3) | Measures for firearms preserved/exhibited by museums, memorial halls and exhibition halls formulated by the State Council public security department ∧ jointly with relevant State Council administrative departments → holds. | `art47_paragraph3_iff`, `art47_paragraph3_negated_iff`, `art47_paragraph3_edges` |
| Art. 48 | Major components of firearms ∨ ammunition used for firearms → relevant provisions of this Law apply; if neither category holds, not triggered. | `art48_iff`, `art48_negated_iff`, `art48_edges` |
| Art. 49 | Firearm management certificates are formulated ∧ formulating authority is the State Council public security department → holds. | `art49_iff`, `art49_negated_iff`, `art49_edges` |
| Art. 50 | Effective from 1996-10-01; valid dates on or after 1996-10-01 established, earlier negated, invalid dates undetermined. | `art50_effective_iff`, `art50_effective_date_boundary` |

**Not included in this batch.** After this batch all articles of this Law are covered by open PRs; historical retroactivity, open-ended "etc." elements and the content of specific measures remain for legal review and authoritative interpretation. Art. 47(1) caliber 4.5 mm is modeled exactly as Nat tenths of a millimetre ≤ 45.

**Usage note.** All seven models give dual iff characterisations for `.established` and `.negated` (#3066); the date model additionally characterises invalid dates as undetermined. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.FirearmsControl.FinalProvisions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/FinalProvisions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_04_030/articles/第046、047、048、049、050条.md`; national coverage registration is in [`data/semantic_coverage/firearms-final-provisions.json`](../../../../data/semantic_coverage/firearms-final-provisions.json).
