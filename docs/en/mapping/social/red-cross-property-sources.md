## Red Cross Law Art. 17: Main Sources of Red Cross Property

Article 17 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) lists five main sources of Red Cross property: member dues, domestic and foreign donations, income from movable and immovable property, government appropriations and other lawful income.

Module `CnLaw.Semantics.Social.RedCrossSociety.PropertySources`, namespace `CnLaw.Semantics.Social.RedCrossSociety.PropertySources`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 17 (main property sources) | Belongs to one of items (1)–(5) → Art. 17 holds. | `art17_property_sources_iff`, `art17_property_sources_negated_iff`, `art17_property_sources_edges` |

**Not included.** Specific findings on the nature and source of each income are left to external facts or authoritative interpretation.

**Usage note.** Art. 17 uses a five-way disjunction. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.PropertySources`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module; quotation includes the complete list); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/PropertySources.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; 18/18 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第017条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-property-sources.json`](../../../../data/semantic_coverage/red-cross-property-sources.json).
