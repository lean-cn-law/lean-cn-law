## Assembly Law Art. 19: Prohibition of Disruption, Attack and Destruction of Lawfully Held Activities

Article 19 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) provides that no person may disrupt, attack or destroy lawfully held assemblies, processions or demonstrations by violence, coercion or other illegal means.

Module `CnLaw.Semantics.Constitutional.Assembly.ProtectionFromDisruption`, namespace `CnLaw.Semantics.Constitutional.Assembly.ProtectionFromDisruption`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 19 (prohibition of disruption) | Lawfully held assembly, procession or demonstration ∧ no combination of (violence, coercion or other illegal means ∧ disruption, attack or destruction) → Art. 19 holds. | `art19_protection_from_disruption_iff`, `art19_protection_from_disruption_negated_iff`, `art19_protection_from_disruption_edges` |

**Not included.** Specific findings on lawful holding, violence, coercion or other illegal means, and disruption, attack or destruction are left to external facts or authoritative interpretation.

**Usage note.** Art. 19 combines lawfully held premises with a prohibitory rule. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.ProtectionFromDisruption`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ProtectionFromDisruption.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第019条.md`; national coverage registration is in [`data/semantic_coverage/assembly-protection-disruption.json`](../../../../data/semantic_coverage/assembly-protection-disruption.json).
