## Black Soil Protection Law Art. 30: Penalties for Illegal Occupation or Damage of Farmland Infrastructure

Article 30 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) provides that where black soil farmland infrastructure is illegally occupied or damaged, agriculture/rural affairs and water administration departments at or above county level order cessation, restoration within a time limit, and impose a fine between one and three times the restoration cost.

Module `CnLaw.Semantics.Ecology.BlackSoil.FarmlandInfrastructurePenalty`, namespace `CnLaw.Semantics.BlackSoil.FarmlandInfrastructurePenalty`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 30 | Where infrastructure is illegally occupied or damaged, order cessation ∧ restoration within time limit ∧ fine between 1× and 3× restoration cost (exact Nat) → Art. 30 holds; unestablished condition not triggered. | `art30_iff`, `art30_negated_iff`, `art30_edges` |

**Not included.** Specific findings on illegal occupation/damage, orders, restoration and restoration costs are left to external facts or authoritative interpretation; the fine range uses exact Nat `restoration cost ≤ fine ≤ 3 × restoration cost`, including both 1× and 3× boundaries.

**Usage note.** Uses the strong Kleene conditional norm `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.FarmlandInfrastructurePenalty`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/FarmlandInfrastructurePenalty.lean --check-downstream` (19 candidates: 19 valid, 0 invalid; 19/19 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第030条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-farmland-infrastructure-penalty.json`](../../../../data/semantic_coverage/black-soil-farmland-infrastructure-penalty.json).
