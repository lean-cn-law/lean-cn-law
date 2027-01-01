## Assembly Law Art. 18: People's Police Maintaining Order and Safeguarding Smooth Conduct

Article 18 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) requires the competent authority, for lawfully held assemblies, processions and demonstrations, to dispatch people's police to maintain traffic and social order and safeguard their smooth conduct.

Module `CnLaw.Semantics.Constitutional.Assembly.PoliceMaintenanceAndProtection`, namespace `CnLaw.Semantics.Constitutional.Assembly.PoliceMaintenanceAndProtection`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 18 (maintaining order and safeguarding) | Lawfully held assembly, procession or demonstration ∧ competent authority dispatches people's police ∧ maintains traffic and social order ∧ safeguards smooth conduct → Art. 18 holds. | `art18_police_maintenance_iff`, `art18_police_maintenance_negated_iff`, `art18_police_maintenance_edges` |

**Not included.** Specific findings on lawful holding, dispatch of police, maintenance of order and safeguarding smooth conduct are left to external facts or authoritative interpretation.

**Usage note.** Art. 18 is a conjunction of four requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.PoliceMaintenanceAndProtection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/PoliceMaintenanceAndProtection.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第018条.md`; national coverage registration is in [`data/semantic_coverage/assembly-police-maintenance.json`](../../../../data/semantic_coverage/assembly-police-maintenance.json).
