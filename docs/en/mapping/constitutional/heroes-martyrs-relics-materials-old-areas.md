## Heroes and Martyrs Protection Law Art. 16: Collection/Protection/Display of Relics and Historical Materials, Research/Compilation/Publicity and Old Revolutionary Area Resources

Article 16 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) requires governments and military departments to strengthen collection, protection and display of relics/historical materials and organise research, compilation and publicity, and encourages old revolutionary areas to use local resources for research, publicity and education.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.RelicsHistoricalMaterialsAndOldAreas`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.RelicsHistoricalMaterialsAndOldAreas`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 16(1) (relics and materials) | Strengthen collection/protection/display ∧ organise research/compilation/publicity → paragraph 1 holds. | `art16_relics_and_materials_iff`, `art16_relics_and_materials_negated_iff`, `art16_relics_and_materials_edges` |
| Art. 16(2) (old revolutionary areas) | Encourage use of resource advantages ∧ conduct research/publicity/education → paragraph 2 holds. | `art16_old_revolutionary_area_iff`, `art16_old_revolutionary_area_negated_iff`, `art16_old_revolutionary_area_edges` |

**Not included.** Specific findings on relics/materials work, old-area resources and research/publicity/education are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.RelicsHistoricalMaterialsAndOldAreas`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/RelicsHistoricalMaterialsAndOldAreas.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第016条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-relics-materials-old-areas.json`](../../../../data/semantic_coverage/heroes-martyrs-relics-materials-old-areas.json).
