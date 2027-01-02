## Electronic Signature Law Art. 36: Commencement

Article 36 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23; the consolidated text retains the original commencement provision) provides that the Law takes effect on 1 April 2005.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Commencement`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Commencement`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 36 (commencement) | Effective date is 2005-04-01 ∧ Law takes effect on 2005-04-01 → Art. 36 holds. | `art36_commencement_iff`, `art36_commencement_negated_iff`, `art36_commencement_edges` |

**Not included.** Specific findings on effective date and taking effect are left to external facts or authoritative interpretation; the effective date follows the text (2005-04-01), with consolidated source identity cn_03_019/2019-04-23.

**Usage note.** Uses `CnLaw.Kernel.TimePeriod.Ymd` exact Gregorian dates; invalid dates fail closed. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Commencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Commencement.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第036条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-commencement.json`](../../../../data/semantic_coverage/electronic-signature-commencement.json).
