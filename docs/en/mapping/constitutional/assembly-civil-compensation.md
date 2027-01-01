## Assembly Law Art. 32: Compensation Liability for Damaging Property or Injuring Others

Article 32 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) provides that where public or private property is damaged or another person's body is injured causing casualties during an assembly, procession or demonstration, compensation liability shall be borne according to law in addition to any punishment under the Criminal Law or the Public Security Administration Penalties Law.

Module `CnLaw.Semantics.Constitutional.Assembly.CivilCompensationOnDamages`, namespace `CnLaw.Semantics.Constitutional.Assembly.CivilCompensationOnDamages`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 32 (civil compensation liability) | During assembly, procession or demonstration ∧ damages property or injures another causing casualties ∧ bears compensation liability per law → Art. 32 holds. | `art32_civil_compensation_iff`, `art32_civil_compensation_negated_iff`, `art32_civil_compensation_edges` |

**Not included.** Specific findings on damage or injury and the amount of compensation are left to external facts or authoritative interpretation; punishment under the Criminal Law or Public Security Administration Penalties Law is handled under those laws.

**Usage note.** Art. 32 is a conjunction of three requirements (civil compensation is independent of criminal or administrative punishment). The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.CivilCompensationOnDamages`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CivilCompensationOnDamages.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第032条.md`; national coverage registration is in [`data/semantic_coverage/assembly-civil-compensation.json`](../../../../data/semantic_coverage/assembly-civil-compensation.json).
