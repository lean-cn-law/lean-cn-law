## Sports Law Art. 57: anti-doping agency

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 57: the State establishes an anti-doping agency; the agency and its inspectors conduct inspections according to legal procedures, relevant units and persons shall cooperate, and no unit or individual may interfere; the agency discloses anti-doping information according to law and accepts public supervision.

Module `CnLaw.Semantics.Administrative.Sports.AntiDopingAgency`, namespace `CnLaw.Semantics.Administrative.Sports.AntiDopingAgency`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 57(1) | Establish anti-doping agency ∧ conduct inspections per legal procedure ∧ relevant units/persons cooperate ∧ no interference → Article 57 satisfied. | `art57_anti_doping_agency_iff`, `art57_anti_doping_agency_negated_iff`, `art57_anti_doping_agency_edges` |
| Article 57(2) (supporting) | Disclose anti-doping information per law ∧ accept public supervision; article and paragraph pinned by theorem. | `art57_anti_doping_agency_iff`, `art57_supporting_provision` |

**Outside this module.** The assessment of inspection procedures, cooperation, interference and information disclosure/supervision — all determined by external norms or facts.

**Scope note.** Article 57 is a six-way conjunction; “shall not interfere” is modelled as a fact of non-interference. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingAgency`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingAgency.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第057条.md`; national coverage entries are in [`data/semantic_coverage/sports-anti-doping-agency.json`](../../../../data/semantic_coverage/sports-anti-doping-agency.json).
