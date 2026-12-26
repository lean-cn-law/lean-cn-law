## Construction safety and quality: which conditions must be checked first?

Module `CnLaw.Semantics.Economic.Construction.SafetyAndQuality`, namespace `CnLaw.Semantics.Economic.Construction.SafetyAndQuality`.

The Construction Law of the People's Republic of China (cn_05_029) was amended for the second time and took effect on 2019-04-23.
This topic verifies the verbatim text of articles 46 to 62 against the pinned repository corpus and builds one batched module in the existing canonical directory CnLaw.Semantics.Economic.Construction.
Article 48 paragraph 2 merely encourages accident insurance for hazardous work and imposes no binding duty model;
article 63 states a declarative right to report, complain or sue over quality accidents and defects and likewise creates no separate model.
Article 60 paragraph 1 on foundation and main-structure quality over a reasonable service life, and the concrete warranty scope and minimum periods under article 62, are set by the State Council and supplied externally rather than invented here.
Unverified facts remain undetermined and are never coded as prohibited.

| Article | Conditions and boundaries | Proofs |
| --- | --- | --- |
| 46 | Working without completed safety training triggers the article 46 bar; an unverified training status leaves the bar undetermined. | `training_bar_iff`, `training_bar_negated_iff`, `training_bar_undetermined_iff` |
| 47 | Either an unlawful direction or an unlawful operation triggers the article 47 bar; both must be negated to clear it. | `violation_bar_iff`, `violation_bar_negated_iff`, `violation_bar_undetermined_iff`, `worker_rights_iff` |
| 48 | Both lawful enrolment and payment of work-injury insurance are required for compliance with article 48 paragraph 1. | `injury_compliance_iff` |
| 49 | For alterations to the main structure or load-bearing structure, construction is barred when the designer's qualification level is insufficient or the design plan is negated; with adequate level and an unverified plan the bar stays undetermined. | `renovation_bar_iff`, `renovation_undetermined` |
| 50 | Demolition complies only when the contractor has safety conditions and its responsible person bears safety responsibility. | `demolition_compliance_iff` |
| 51 | On an accident during construction, emergency measures and timely statutory reporting are both binding duties; either missing leaves compliance incomplete. | `accident_response_iff` |
| 52 | Quality conforms only when it meets national safety standards and the current standards remain adequate for safety. | `safety_conformity_iff` |
| 53 | The certification body issues the certificate only upon a voluntary application and a passing assessment. | `certification_iff` |
| 54 | The article 54 bar applies when the owner demands reduced quality and the designer or builder fails to refuse; no owner demand means no bar. | `reduction_bar_iff` |
| 55 | With at least one subcontract and an established subcontract quality fault, the general contractor bears joint liability for that subcontracted work. | `joint_liability_iff`, `no_subcontract_no_joint` |
| 56 | Survey and design documents must simultaneously satisfy statutes, quality and safety standards, technical codes, and the contract. | `design_file_iff` |
| 57 | Designation of either a manufacturer or a supplier by the design unit triggers the article 57 bar, kept distinct from the owner's designation under article 25. | `designer_designation_iff` |
| 58 | Compliance with article 58 paragraph 2 requires building to the approved drawings, no shortcutting of materials or work, and no unauthorized design change. | `construction_compliance_iff` |
| 59 | Materials, components and equipment may be used only after inspection and a passing result; a passing quality claim without inspection does not open the gate. | `material_gate_iff`, `uninspected_blocks`, `material_gate_negated_iff`, `material_gate_undetermined_iff` |
| 60 | A discovered roof or wall leakage or cracking defect left unrepaired at completion breaches the repair duty in article 60 paragraph 2. | `repair_duty_iff` |
| 61 | Delivery is permitted only with complete technical and economic records and a signed warranty, following an acceptance inspection that passes. | `delivery_gate_iff`, `delivery_without_acceptance` |
| 62 | The warranty duty applies when the defect falls within the warranty scope and the externally supplied minimum warranty period has not elapsed. | `warranty_duty_iff` |

Quotations match the 2019 amended Construction Law verbatim. Voluntary application gates certification;
joint subcontract liability depends on the actual number of subcontractors and is kept separate from the general contractor's responsibility for the whole work.
The owner's designation under article 25 and the designer's designation under article 57 are separate subject-scoped predicates.
