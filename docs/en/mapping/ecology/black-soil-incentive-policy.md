## Black Soil Protection Law Art. 23: Incentive Policy Combining Use with Nurturing and Protection-Effect Orientation

Article 23 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) provides that the State implements an incentive policy combining utilization with nurturing and oriented towards protection effects, and grants rewards and subsidies according to relevant State provisions to agricultural operators adopting black soil protection, governance and restoration measures.

Module `CnLaw.Semantics.Ecology.BlackSoil.IncentivePolicy`, namespace `CnLaw.Semantics.BlackSoil.IncentivePolicy`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 23 | Combine use with nurturing ∧ protection-effect orientation ∧ implement incentive policy ∧ grant rewards/subsidies according to State provisions → Art. 23 holds. | `art23_iff`, `art23_negated_iff`, `art23_edges` |

**Not included.** Specific findings on incentive policy, protection effects, rewards/subsidies and measures are left to external facts or authoritative interpretation; the scope of "agricultural operators" and "relevant State provisions" is left to authoritative interpretation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.IncentivePolicy`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/IncentivePolicy.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第023条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-incentive-policy.json`](../../../../data/semantic_coverage/black-soil-incentive-policy.json).
