## Territorial Sea and Contiguous Zone Law Art. 16: formulation of relevant regulations

The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25), Article 16: the PRC Government formulates relevant regulations in accordance with this Law.

Module `CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations`, namespace `CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations`. Distinct from the existing `TerritorialSea` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 16 (regulations) | PRC Government formulates relevant regulations in accordance with this Law → Article 16 satisfied. | `art16_implementing_regulations_iff`, `art16_implementing_regulations_negated_iff`, `art16_implementing_regulations_edges` |

**Outside this module.** The assessment of formulating organ and legal basis — all determined by external norms or facts.

**Scope note.** Article 16 is a single-element requirement. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; killed 2/2, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_022/articles/第016条.md`; national coverage entries are in [`data/semantic_coverage/territorial-sea-implementing-regulations.json`](../../../../data/semantic_coverage/territorial-sea-implementing-regulations.json).
