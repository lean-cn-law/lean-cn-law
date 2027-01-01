## Patent Law Art. 51: Implementation of Open Licences, Annual Fee Reduction and Licence-Type Restrictions

Article 51 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) has three paragraphs covering notice, payment and acquisition of an open licence, annual fee reduction, and ordinary licence negotiation with prohibitions on exclusive or sole licences.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`. It does not duplicate existing `PatentOpenLicense`, `PatentOpenLicenseDeclarations` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 51 para. 1 | Where a person is willing to implement an open-licensed patent, written notice ∧ payment per announced method/standard ∧ obtaining implementation licence are required; no willingness is not triggered. | `art51_paragraph1_iff`, `art51_paragraph1_negated_iff`, `art51_paragraph1_edges` |
| Art. 51 para. 2 | During the open licence implementation period, annual fees paid by the patentee are reduced accordingly; outside the period is not triggered. | `art51_paragraph2_iff`, `art51_paragraph2_negated_iff`, `art51_paragraph2_edges` |
| Art. 51 para. 3 | Negotiated ordinary licence ∧ no exclusive licence ∧ no sole licence → para. 3 holds. | `art51_paragraph3_iff`, `art51_paragraph3_negated_iff`, `art51_paragraph3_edges` |

**Not included.** Specific findings on willingness, written notice, fee payment, annual fee reduction and licence types are left to external facts or authoritative interpretation.

**Usage note.** Paragraphs 1 and 2 use the conditional norm `condition.not.or consequence`; paragraph 3 uses strong Kleene conjunction. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseImplementation.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第051条.md`; national coverage registration is in [`data/semantic_coverage/patent-open-license-implementation.json`](../../../../data/semantic_coverage/patent-open-license-implementation.json).
