## Assembly Law Art. 3: Safeguards by People's Governments for the Exercise of Rights

Article 3 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) provides that people's governments at all levels shall safeguard citizens' exercise of the rights of assembly, procession and demonstration in accordance with this Law.

Module `CnLaw.Semantics.Constitutional.Assembly.RightsSafeguards`, namespace `CnLaw.Semantics.Constitutional.Assembly.RightsSafeguards`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3 (safeguarding rights) | Citizens exercise assembly, procession and demonstration rights ∧ governments at all levels safeguard per this Law → Art. 3 holds. | `art3_rights_safeguards_iff`, `art3_rights_safeguards_negated_iff`, `art3_rights_safeguards_edges` |

**Not included.** Specific performance and findings on exercise of rights and government safeguards are left to external facts or authoritative interpretation.

**Usage note.** Art. 3 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.RightsSafeguards`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/RightsSafeguards.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/assembly-rights-safeguards.json`](../../../../data/semantic_coverage/assembly-rights-safeguards.json).
