## Assembly Law Art. 22: Temporary Cordon and Prohibition of Crossing Without Permission

Article 22 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) provides that where an assembly, procession or demonstration is held or passes near designated organs, the competent authority may set a temporary cordon nearby, which may not be crossed without police permission.

Module `CnLaw.Semantics.Constitutional.Assembly.TemporaryCordon`, namespace `CnLaw.Semantics.Constitutional.Assembly.TemporaryCordon`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 22 (temporary cordon) | Held or passing at designated organs ∧ competent authority sets a temporary cordon ∧ no crossing without police permission → Art. 22 holds. | `art22_temporary_cordon_iff`, `art22_temporary_cordon_negated_iff`, `art22_temporary_cordon_edges` |

**Not included.** Specific findings on the designated organs, cordon setting and crossing without permission are left to external facts or authoritative interpretation; "may set" is discretionary and marked by input facts.

**Usage note.** Art. 22 combines two requirements with a prohibitory rule. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.TemporaryCordon`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/TemporaryCordon.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第022条.md`; national coverage registration is in [`data/semantic_coverage/assembly-temporary-cordon.json`](../../../../data/semantic_coverage/assembly-temporary-cordon.json).
