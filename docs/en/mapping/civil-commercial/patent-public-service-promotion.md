## Patent Law Art. 48: Patent Public Services and Implementation Promotion

Article 48 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) requires the patent administration department under the State Council and local patent management departments, together with relevant departments at the same level, to take measures to strengthen patent public services and promote patent implementation and application.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicServicePromotion`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicServicePromotion`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 48 | Taking measures jointly with same-level departments ∧ strengthening patent public services ∧ promoting patent implementation and application → Art. 48 holds. | `art48_iff`, `art48_negated_iff`, `art48_edges` |

**Not included.** Specific findings on measures, services and promotion are left to external facts or authoritative interpretation; the State Council patent administration department and local patent management departments are responsible subjects without separate subject-type gating.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicServicePromotion`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicServicePromotion.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第048条.md`; national coverage registration is in [`data/semantic_coverage/patent-public-service-promotion.json`](../../../../data/semantic_coverage/patent-public-service-promotion.json).
