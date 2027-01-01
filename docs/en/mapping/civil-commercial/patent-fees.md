## Patent Law Art. 81: Fee Payment for Patent Applications and Other Formalities

Article 81 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) provides that fees shall be paid according to regulations when applying to the State Council patent administration department for a patent and handling other formalities.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFees`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFees`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 81 | Where a patent is applied for or other formalities are handled with the State Council patent administration department, fees must be paid according to regulations; no application or formality is treated as not triggered. | `art81_iff`, `art81_negated_iff`, `art81_edges` |

**Not included.** Specific findings on applications, other formalities and prescribed fee amounts are left to external facts or authoritative interpretation.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFees`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFees.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第081条.md`; national coverage registration is in [`data/semantic_coverage/patent-fees.json`](../../../../data/semantic_coverage/patent-fees.json).
