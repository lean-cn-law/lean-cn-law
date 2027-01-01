## Assembly Law Art. 12: Grounds for Refusing Permission

Article 12 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) lists four grounds on which permission for an applied assembly, procession or demonstration is refused.

Module `CnLaw.Semantics.Constitutional.Assembly.NonPermissionGrounds`, namespace `CnLaw.Semantics.Constitutional.Assembly.NonPermissionGrounds`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 12 (grounds for non-permission) | Application for assembly, procession or demonstration ∧ one of items (1)–(4) applies → permission refused; Art. 12 holds. | `art12_non_permission_grounds_iff`, `art12_non_permission_grounds_negated_iff`, `art12_non_permission_grounds_edges` |

**Not included.** Specific findings on the application and whether the four grounds apply are left to external facts or authoritative interpretation.

**Usage note.** Art. 12 is the conjunction of the application and a disjunction of the four grounds. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.NonPermissionGrounds`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module; quotation complete with list items); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/NonPermissionGrounds.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; 18/18 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第012条.md`; national coverage registration is in [`data/semantic_coverage/assembly-non-permission-grounds.json`](../../../../data/semantic_coverage/assembly-non-permission-grounds.json).
