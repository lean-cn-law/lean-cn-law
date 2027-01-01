## Patent Law Art. 18: Patent Agency Entrustment and Confidentiality

Article 18 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) has three paragraphs: foreign entities without habitual residence or business office in China must entrust a legally established patent agency for patent matters in China; Chinese entities or individuals may entrust a patent agency domestically; patent agencies must comply with laws and regulations, handle matters pursuant to entrustment, bear confidentiality duties, and specific management measures are prescribed by the State Council.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAgency`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAgency`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 18 para. 1 | Where a foreign entity without residence applies or handles other patent matters in China, it must entrust a legally established patent agency; not handling is treated as not triggered. | `art18_paragraph1_iff`, `art18_paragraph1_negated_iff`, `art18_paragraph1_edges` |
| Art. 18 para. 2 | Where a Chinese entity or individual applies or handles other patent matters domestically, it may entrust a legally established patent agency; not handling is treated as not triggered. | `art18_paragraph2_iff`, `art18_paragraph2_negated_iff`, `art18_paragraph2_edges` |
| Art. 18 para. 3 | Comply with laws ∧ handle pursuant to entrustment ∧ confidentiality before publication/announcement ∧ State Council management measures → para. 3 holds. | `art18_paragraph3_iff`, `art18_paragraph3_negated_iff`, `art18_paragraph3_edges` |

**Not included.** Determination of subject qualifications, legal establishment, entrustment, confidentiality duties and management measures is left to external facts or authoritative interpretation; "may" in paragraph 2 is permissive rather than mandatory.

**Usage note.** Paragraphs 1 and 2 use the conditional norm `condition.not.or consequence`; paragraph 3 uses strong Kleene conjunction. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAgency`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAgency.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第018条.md`; national coverage registration is in [`data/semantic_coverage/patent-agency.json`](../../../../data/semantic_coverage/patent-agency.json).
