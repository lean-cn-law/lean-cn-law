## Territorial Sea and Contiguous Zone Law Art. 7: obligations of foreign submarines in innocent passage

The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25), Article 7: foreign submarines and other submersibles transiting the PRC's territorial sea must navigate on the surface and show their flags.

Module `CnLaw.Semantics.Constitutional.TerritorialSea.SubmarinePassage`, namespace `CnLaw.Semantics.Constitutional.TerritorialSea.SubmarinePassage`. Distinct from the existing `TerritorialSea` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 7 (submarine passage) | Foreign submarine/submersible transits PRC territorial sea ∧ navigates on surface ∧ displays flag → Article 7 satisfied. | `art7_submarine_passage_iff`, `art7_submarine_passage_negated_iff`, `art7_submarine_passage_edges` |

**Outside this module.** The assessment of transit and performance of obligations — all determined by external norms or facts.

**Scope note.** Article 7 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.SubmarinePassage`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.SubmarinePassage.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_022/articles/第007条.md`; national coverage entries are in [`data/semantic_coverage/territorial-sea-submarine-passage.json`](../../../../data/semantic_coverage/territorial-sea-submarine-passage.json).
