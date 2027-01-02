## Red Cross Law Art. 25: Prohibitory Protection of Red Cross Property

Article 25 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) prohibits any organisation or individual from privately distributing, misappropriating, withholding or embezzling Red Cross property.

Module `CnLaw.Semantics.Social.RedCrossSociety.PropertyProtection`, namespace `CnLaw.Semantics.Social.RedCrossSociety.PropertyProtection`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 25 (prohibitory protection) | No private distribution, misappropriation, withholding or embezzlement of Red Cross property → Art. 25 holds. | `art25_property_protection_iff`, `art25_property_protection_negated_iff`, `art25_property_protection_edges` |

**Not included.** Specific findings on private distribution, misappropriation, withholding and embezzlement are left to external facts or authoritative interpretation.

**Usage note.** Art. 25 is a prohibitory rule (none of the four conducts may occur). The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.PropertyProtection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/PropertyProtection.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第025条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-property-protection.json`](../../../../data/semantic_coverage/red-cross-property-protection.json).
