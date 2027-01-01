## Heroes and Martyrs Protection Law Art. 15: Encouraging Research on Deeds/Spirit and Guidance by Historical Materialism

Article 15 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides that the State encourages and supports research on the deeds and spirit of heroes and martyrs, and understands and records history guided by dialectical and historical materialism.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.ResearchAndHistoricalMaterialism`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.ResearchAndHistoricalMaterialism`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 15 (research and materialism) | Encourage/support research ∧ understand/record history under materialism → Art. 15 holds. | `art15_research_and_historical_materialism_iff`, `art15_research_and_historical_materialism_negated_iff`, `art15_research_and_historical_materialism_edges` |

**Not included.** Specific findings on research support and materialist guidance are left to external facts or authoritative interpretation.

**Usage note.** Art. 15 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.ResearchAndHistoricalMaterialism`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/ResearchAndHistoricalMaterialism.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第015条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-research-materialism.json`](../../../../data/semantic_coverage/heroes-martyrs-research-materialism.json).
