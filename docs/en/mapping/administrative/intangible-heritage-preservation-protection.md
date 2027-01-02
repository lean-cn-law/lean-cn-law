## Intangible Cultural Heritage Law Art. 3: Preservation and Protection Measures

Article 3 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides that the State preserves intangible cultural heritage through identification, recording and archiving measures, and protects heritage reflecting fine traditional culture with historical, literary, artistic or scientific value through transmission and dissemination measures.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.PreservationAndProtectionMeasures`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.PreservationAndProtectionMeasures`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3 preservation | State adopts identification, recording and archiving measures ∧ preserves intangible heritage → preservation requirement holds. | `art3_preservation_measures_iff`, `art3_preservation_measures_negated_iff`, `art3_preservation_measures_edges` |
| Art. 3 protection | Reflects fine traditional culture ∧ has historical, literary, artistic or scientific value ∧ adopts transmission or dissemination measures → protection requirement holds. | `art3_protection_measures_iff`, `art3_protection_measures_negated_iff`, `art3_protection_measures_edges` |

**Not included.** Specific findings on values, measures and preservation or protection conduct are left to external facts or authoritative interpretation.

**Usage note.** The clauses are modeled separately and share the complete quotation of Art. 3. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PreservationAndProtectionMeasures`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PreservationAndProtectionMeasures.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-preservation-protection.json`](../../../../data/semantic_coverage/intangible-heritage-preservation-protection.json).
