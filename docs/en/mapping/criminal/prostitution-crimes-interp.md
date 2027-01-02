# Prostitution Crimes Judicial Interpretation (Fa Shi [2017] No. 13) Mapping

- **Module path**: `CnLaw/Semantics/Criminal/GeneralProvisions/ProstitutionCrimesInterp.lean`
- **Namespace**: `CnLaw.Semantics.Criminal.GeneralProvisions.ProstitutionCrimesInterp`
- **Primary source**: Interpretation of the SPC and SPP on Several Issues Concerning the Application of Law in Handling Criminal Cases of Organizing, Forcing, Inducing, Harboring, or Introducing Prostitution (Fa Shi [2017] No. 13, effective 2017-07-25)
- **Companion statute**: Criminal Law of the PRC (`cn_08_001`) Arts. 95, 234, 236, 358, 359, and 360, bridged to `OrganizingProstitutionCrimes`, `SolicitingProstitutionCrimes`, and `VenerealDiseaseProstitutionCrime`

## Rule and Theorem Mapping

| Articles | Models & Theorems | Legal Meaning and Scope |
| :--- | :--- | :--- |
| Arts. 1–5 | `art1OrganizingThreshold`, `art2OrganizingSerious`, `art3RouteOf`, `art4OrdinaryStaffExcluded`, `art5AssistingSerious` | 3-worker threshold for organizing prostitution; 1,000,000 RMB / 500,000 RMB serious profit thresholds; ordinary staff exclusion; preserves undetermined when there is no explicit negation |
| Arts. 6–7 | `art6ForcingSerious`, `art7CombinedWithRapeBridge`, `arts6_7_anchors_and_rape_joinder_bridge` | Forcing even 1 girl under 14 triggers serious tier; concurrent rape routes to mandatory combined punishment under Art. 358(3); preserves undetermined when there is no explicit negation |
| Arts. 8–9 | `art8SolicitingThreshold`, `art8GirlJoinderRoute`, `art9SolicitingSerious` | Inducing 1 person or harboring/introducing 2 persons (or 1 vulnerable person) triggers Art. 359; inducing both under-14 girls and others results in combined convictions |
| Arts. 11–13 | `art12HivTransmissionSeriousInjury`, `art13FineFloorFen`, `art12_art13_anchors_and_edges` | Knowing HIV transmission maps to serious injury under Art. 234(2) (noting the 2018 agency rename); preserves undetermined when there is no explicit negation; minimum 2x proceeds fine floor |

## Scope Boundary

- This module formalizes the literal text of Fa Shi [2017] No. 13 and does not replace judicial assessment of normal wages or catch-all serious circumstances.
- Three-valued strong Kleene evaluators return negated only upon explicit negation of a required element; if there is no explicit negation while material facts remain unresolved, they return undetermined.
