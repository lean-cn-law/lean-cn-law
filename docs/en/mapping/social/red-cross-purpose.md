## Red Cross Law Art. 1: Legislative Purpose

Article 1 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) provides that the Law is enacted to protect human life and health, safeguard human dignity, promote the humanitarian spirit, advance peace and progress, and safeguard and regulate the lawful performance of Red Cross duties.

Module `CnLaw.Semantics.Social.RedCrossSociety.Purpose`, namespace `CnLaw.Semantics.Social.RedCrossSociety.Purpose`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 (legislative purpose) | Protects life and health ∧ safeguards human dignity ∧ promotes humanitarian spirit ∧ advances peace and progress ∧ safeguards and regulates lawful Red Cross duties → Art. 1 holds. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Not included.** Realisation and specific findings on the five purposes are left to external facts or authoritative interpretation.

**Usage note.** Art. 1 is a conjunction of five purposes. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Purpose.lean --check-downstream` (17 candidates: 17 valid, 0 invalid; 17/17 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-purpose.json`](../../../../data/semantic_coverage/red-cross-purpose.json).
