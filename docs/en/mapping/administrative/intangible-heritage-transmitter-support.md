## Intangible Cultural Heritage Law Art. 30: Measures Supporting Representative Transmitters

Article 30 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides that county-level and above culture departments, as needed, take one of four listed measures to support representative transmitters of representative intangible cultural heritage items in inheritance and dissemination.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.TransmitterSupportMeasures`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.TransmitterSupportMeasures`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 30 (support measures) | County-level or above culture department ∧ supports representative transmitters as needed ∧ takes one of items (1)–(4) → Art. 30 holds. | `art30_transmitter_support_measures_iff`, `art30_transmitter_support_measures_negated_iff`, `art30_transmitter_support_measures_edges` |

**Not included.** Specific findings on culture departments, support as needed and the four measures are left to external facts or authoritative interpretation.

**Usage note.** Art. 30 combines the culture department and support-as-needed requirements with a disjunction of the four measures; the quotation includes the full list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.TransmitterSupportMeasures`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module; quotation complete with list items); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/TransmitterSupportMeasures.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; 22/22 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第030条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-transmitter-support.json`](../../../../data/semantic_coverage/intangible-heritage-transmitter-support.json).
