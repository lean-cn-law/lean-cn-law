## Territorial Sea and Contiguous Zone Law Art. 17: Effective Date

Article 17 of the PRC Law on the Territorial Sea and the Contiguous Zone (`cn_02_022`, adopted and effective 1992-02-25) provides that this Law takes effect on the date of promulgation.

Module `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaCommencement`, namespace `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaCommencement`. It does not duplicate the existing `TerritorialSea` module.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 17 (effective date) | This Law takes effect on the date of promulgation → the Art. 17 requirement holds. | `art17_territorial_sea_commencement_iff`, `art17_territorial_sea_commencement_negated_iff`, `art17_territorial_sea_commencement_edges` |

**Not included.** Determining the date of promulgation and the effective date is left to external facts or authoritative interpretation.

**Usage note.** Art. 17 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaCommencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/TerritorialSea/TerritorialSeaCommencement.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_022/articles/第017条.md`; national coverage registration is in [`data/semantic_coverage/territorial-sea-commencement.json`](../../../../data/semantic_coverage/territorial-sea-commencement.json).
