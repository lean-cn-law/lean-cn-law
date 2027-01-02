## Territorial Sea and Contiguous Zone Law Art. 1: legislative purpose

The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25), Article 1: this Law is enacted to exercise the PRC's sovereignty over its territorial sea and control rights over its contiguous zone, and to safeguard national security and maritime rights and interests.

Module `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaPurpose`, namespace `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaPurpose`. Distinct from the existing `TerritorialSea` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1 (legislative purpose) | Exercises sovereignty over territorial sea ∧ control rights over contiguous zone ∧ safeguards national security and maritime rights/interests → Article 1 purpose satisfied. | `art1_territorial_sea_purpose_iff`, `art1_territorial_sea_purpose_negated_iff`, `art1_territorial_sea_purpose_edges` |

**Outside this module.** The assessment of sovereignty, control rights, national security and maritime rights/interests — all determined by external norms or facts.

**Scope note.** Article 1 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaPurpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaPurpose.lean --check-downstream` (9 candidates: 9 valid, 0 invalid; killed 9/9, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_022/articles/第001条.md`; national coverage entries are in [`data/semantic_coverage/territorial-sea-purpose.json`](../../../../data/semantic_coverage/territorial-sea-purpose.json).
