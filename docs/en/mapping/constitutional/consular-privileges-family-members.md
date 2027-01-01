## Consular Privileges Regulations Art. 21: Privileges and Immunities of Spouses and Minor Children Living with Consular Members

Article 21 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides that spouses and minor children living with consular officers, consular administrative and technical staff, or consular service staff enjoy the privileges and immunities of those members under Arts. 7, 17, 18 and 19 respectively, except Chinese citizens or foreigners permanently resident in China.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.FamilyMembers`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.FamilyMembers`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 21 (officer family) | Spouse/minor children living with consular officer ∧ not excluded status → enjoy corresponding privileges. | `art21_officer_family_iff`, `art21_officer_family_negated_iff`, `art21_officer_family_edges` |
| Art. 21 (admin/technical family) | Spouse/minor children living with admin/technical staff ∧ not excluded status → enjoy corresponding privileges. | `art21_admin_technical_family_iff`, `art21_admin_technical_family_negated_iff`, `art21_admin_technical_family_edges` |
| Art. 21 (service staff family) | Spouse/minor children living with service staff ∧ not excluded status → enjoy corresponding privileges. | `art21_service_staff_family_iff`, `art21_service_staff_family_negated_iff`, `art21_service_staff_family_edges` |

**Not included.** Specific findings on living together, minority, Chinese citizenship or permanent residence and content of privileges are left to external facts or authoritative interpretation.

**Usage note.** Divided by three categories sharing the complete Article 21 quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.FamilyMembers`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/FamilyMembers.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; 18/18 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第021条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-family-members.json`](../../../../data/semantic_coverage/consular-privileges-family-members.json).
