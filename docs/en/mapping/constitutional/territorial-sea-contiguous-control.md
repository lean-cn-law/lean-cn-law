## Territorial Sea and Contiguous Zone Law Art. 13: control rights in the contiguous zone

The Territorial Sea and Contiguous Zone Law of the PRC (`cn_02_022`, adopted and effective 1992-02-25), Article 13: the PRC has the right to exercise control within its contiguous zone to prevent and punish violations of laws and regulations concerning security, customs, fiscal, sanitary or entry-exit administration committed in its land territory, internal waters or territorial sea.

Module `CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights`, namespace `CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights`. Distinct from the existing `TerritorialSea` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 13 (contiguous zone control) | PRC exercises control in contiguous zone ∧ to prevent/punish listed violations in land territory, internal waters or territorial sea → Article 13 satisfied. | `art13_contiguous_zone_control_iff`, `art13_contiguous_zone_control_negated_iff`, `art13_contiguous_zone_control_edges` |

**Outside this module.** The assessment of control rights and listed violations — all determined by external norms or facts.

**Scope note.** Article 13 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_022/articles/第013条.md`; national coverage entries are in [`data/semantic_coverage/territorial-sea-contiguous-control.json`](../../../../data/semantic_coverage/territorial-sea-contiguous-control.json).
