## Patent Law Art. 55: Compulsory Licence and Export of Medicines for Public Health Purposes

Article 55 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) provides that for public health purposes, the State Council patent administration department may grant a compulsory licence to manufacture and export a patented medicine to countries or regions complying with relevant international treaties to which the PRC is a party.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicHealthCompulsoryLicense`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicHealthCompulsoryLicense`. It does not duplicate existing `PatentCompulsoryLicense` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 55 | Where for public health purposes ∧ a patented medicine is involved, the State Council patent administration department may grant a compulsory licence to manufacture and export to treaty-compliant countries/regions; unestablished preconditions are treated as not triggered. | `art55_iff`, `art55_negated_iff`, `art55_edges` |

**Not included.** Determination of public health purposes, patented medicines and treaty-compliant countries/regions is left to external facts or authoritative interpretation; "may" is permissive.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicHealthCompulsoryLicense`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicHealthCompulsoryLicense.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第055条.md`; national coverage registration is in [`data/semantic_coverage/patent-public-health-compulsory-license.json`](../../../../data/semantic_coverage/patent-public-health-compulsory-license.json).
