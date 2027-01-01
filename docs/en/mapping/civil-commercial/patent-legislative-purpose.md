## Patent Law Art. 1: Legislative Purpose

Article 1 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) states that the Law is enacted to protect the legitimate rights and interests of patentees, encourage inventions, promote the application of inventions, improve innovation capacity, and promote scientific and technological progress and economic and social development.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLegislativePurpose`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLegislativePurpose`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 | Protect patentees' rights ∧ encourage inventions ∧ promote application ∧ improve innovation capacity ∧ promote scientific progress ∧ promote economic and social development → Art. 1 purpose holds. | `art1_iff`, `art1_negated_iff`, `art1_edges` |

**Not included.** Specific findings on realisation of the six legislative purposes are left to external facts or authoritative interpretation; this provision states legislative purpose and does not directly create specific rights or obligations.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLegislativePurpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentLegislativePurpose.lean --check-downstream` (21 candidates: 21 valid, 0 invalid; 21/21 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/patent-legislative-purpose.json`](../../../../data/semantic_coverage/patent-legislative-purpose.json).
