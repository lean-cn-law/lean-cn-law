## Assembly, Procession and Demonstration Law Art. 1: Legislative Purpose and Constitutional Basis

Article 1 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) provides that the Law is enacted to safeguard citizens' lawful exercise of the rights of assembly, procession and demonstration, maintain social stability and public order, and in accordance with the Constitution.

Module `CnLaw.Semantics.Constitutional.Assembly.Purpose`, namespace `CnLaw.Semantics.Constitutional.Assembly.Purpose`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 (legislative purpose) | Safeguards lawful exercise of assembly, procession and demonstration rights ∧ maintains social stability and public order ∧ based on the Constitution → Art. 1 holds. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Not included.** Specific findings on rights protection, social stability and public order and constitutional basis are left to external facts or authoritative interpretation.

**Usage note.** Art. 1 is a conjunction of three requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/Purpose.lean --check-downstream` (9 candidates: 9 valid, 0 invalid; 9/9 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/assembly-purpose.json`](../../../../data/semantic_coverage/assembly-purpose.json).
