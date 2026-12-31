## Ship Tonnage Tax Law Art. 21: definitions

The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01), Article 21 defines: net tonnage (stated in the ship tonnage certificate issued or authorized by the flag state/region government); non-self-propelled ship (without power, driven by external force); non-self-propelled barge (registered as barge); fishing/aquaculture vessel (registered with PRC fishery ship administration as fishing or aquaculture vessel); tugboat (professional vessel used to tow/push transport ships); tonnage tax license period (period calculated by Gregorian calendar year and day).

Module `CnLaw.Semantics.Economic.TonnageTax.Definitions`, namespace `CnLaw.Semantics.Economic.TonnageTax.Definitions`. Distinct from the existing `TonnageTax` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 21 (definitions) | All six statutory definitions satisfied → Article 21 satisfied. | `art21_definitions_iff`, `art21_definitions_negated_iff`, `art21_definitions_edges` |

**Outside this module.** The assessment of each definition's content — all determined by external norms or facts.

**Scope note.** Article 21 is a six-way definitional conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.TonnageTax.Definitions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.Definitions.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_051/articles/第021条.md`; national coverage entries are in [`data/semantic_coverage/tonnage-tax-definitions.json`](../../../../data/semantic_coverage/tonnage-tax-definitions.json).
