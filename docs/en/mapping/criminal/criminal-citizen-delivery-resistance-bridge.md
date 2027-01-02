# Formalization Mapping: Citizen Delivery (`CPL` Art. 84) × 2025 Assaulting-Police Interpretation × Self-Defense

- **Module Path**: `CnLaw/Semantics/Criminal/GeneralProvisions/CitizenDeliveryAndResistanceBridge.lean`
- **Namespace**: `CnLaw.Semantics.Criminal.GeneralProvisions.CitizenDeliveryAndResistanceBridge`
- **Reused Modules**: `CoerciveMeasuresPartA` (`CPL` Art. 84), `PublicOrderAndJudicialIntegrity` (2025 Assaulting-Police Interpretation Arts. 1, 8), `PersonalRightsAndSelfDefense` (Criminal Law Art. 20)

## I. Rule and Theorem Mapping

| Bridge Node | Core Models & Theorems | Legal Meaning & Verification Scope |
| :--- | :--- | :--- |
| Lawful citizen delivery gate | `citizenDeliveryLawfulness`, `citizen_delivery_lawfulness_iff` | Requires one of the four Art. 84 statutory grounds plus necessary means; otherwise returns `.negated` |
| Actor routing & assaulting-police exclusion | `citizenDeliveryResistanceRouting`, `citizen_delivery_bridge_and_assault_police_exclusion` | Excludes assaulting-police liability for ordinary citizens and auxiliary police without officers present (Art. 8(1) expressly addresses auxiliary police assisting on-duty officers, and auxiliary police are not Criminal Law Art. 277(5) police officers); lawful citizen delivery bars Art. 20 self-defense prerequisite; unlawful/excessive delivery enters Art. 20 evaluation; minor escape resistance against on-duty police is excluded from violent assault |

## II. Scope & Three-Valued Semantics Statement

- Reuses existing modules without creating duplicate coverage shards, and remains doctrinally neutral on whether citizen delivery represents delegated public authority or private self-help.
- In three-valued strong Kleene predicates, an undetermined input keeps the output undetermined only when it can still affect the result, rather than silently collapsing to negated (strong Kleene semantics is not a criminal standard of proof).
