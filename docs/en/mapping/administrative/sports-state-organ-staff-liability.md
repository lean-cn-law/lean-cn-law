## Sports Law Art. 109: liability of state organs and their staff

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 109: where state organs and their staff violate this Law and engage in any listed behavior — (1) failing to investigate violations according to law; (2) embezzling, misappropriating, withholding, deducting or privately dividing sports funds; (3) violating sports ethics and event rules, committing fraud or favoritism when organizing sports events; (4) other failures to perform duties according to law — their unit, competent department or superior organ shall order correction, and responsible leaders and directly responsible personnel shall be given sanctions according to law.

Module `CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability`, namespace `CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 109 (liability) | State organ/staff violate Law ∧ any listed behavior ∧ ordered to correct ∧ responsible personnel sanctioned → Article 109 satisfied. | `art109_state_organ_staff_liability_iff`, `art109_state_organ_staff_liability_negated_iff`, `art109_state_organ_staff_liability_edges` |

**Outside this module.** The assessment of the four listed behaviors and types of sanctions — all determined by external norms or facts; “any one” is assessed as a whole.

**Scope note.** Article 109 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第109条.md`; national coverage entries are in [`data/semantic_coverage/sports-state-organ-staff-liability.json`](../../../../data/semantic_coverage/sports-state-organ-staff-liability.json).
