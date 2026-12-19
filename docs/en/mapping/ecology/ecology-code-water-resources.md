## Ecological Environment Code · Water resources, groundwater and water conservation

[Ecological Environment Code of the People’s Republic of China](https://raw.githubusercontent.com/lexifina/china-law/8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f/法律/生态环境法典/第0782条.md) (national law identifier `cn_07_001`, effective 2026-08-15). Quotations for this topic are taken verbatim from repository anchor `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`, files `法律/生态环境法典/第0782条.md` through `第0793条.md`, and follow the paragraph numbering in the national skeleton `CnLawNational/S/Ecology/S001`.

Module `CnLaw.Semantics.Ecology.EcologicalCode.WaterResources`, namespace `CnLaw.Semantics.Ecology.EcologicalCode.WaterResources`.

| Provision | Question and result | Theorems |
| --- | --- | --- |
| 784.1 | When preparing water development and utilization plans or dispatching water resources, rivers require a reasonable flow, lakes, reservoirs and groundwater require a reasonable level, and the water body’s natural purification capacity must be maintained. A negated requirement prevents a finding of full compliance. | `flow_level_iff` |
| 784.1 | Development or use of water resources in arid and semi-arid areas requires full consideration of ecological water needs. Outside those areas the requirement is not triggered; within them, whether consideration is sufficient is an open standard assessed externally. | `arid_consideration_required` |
| 786.3 | Groundwater reserves may not be drawn upon except in special drought years or upon major emergencies. A violation is established only when reserve status and actual use are established and both exceptions are negated; an unresolved exception leaves the result undetermined. | `reserve_violation_iff`, `reserve_exception_defeats`, `reserve_pending_exception` |
| 788.1 | Preparation of national economic and social development plans and territorial spatial master plans, and the layout of major construction projects, must fit local water resource conditions and flood control requirements and undergo scientific demonstration. A negated condition establishes breach; unresolved facts remain undetermined. | `water_assessment_breach_iff` |
| 788.1 | Even when water resource fit and flood control fit are established, scientific demonstration remains a necessary condition and cannot be replaced by the other two findings. | `scientific_demonstration_required` |
| 793.3 | New construction, expansion and reconstruction projects must formulate water-saving measures, build supporting water-saving facilities, and synchronize design, construction and commissioning/use of those facilities with the main works. The five requirements are conjunctive; a project of unresolved type is neither presumed covered nor excluded. | `water_saving_breach_iff`, `unknown_project_not_established` |
| 793.6 | Water uses including urban greening, road sweeping, vehicle washing, construction and ecological landscaping should prioritize reclaimed water meeting standards. Whether availability of compliant reclaimed water is an element of breach is preserved as two unverified candidate readings: Reading A requires the use to be in scope, compliant reclaimed water to be available and reclaimed water not to be used; Reading B requires only that the use be in scope and reclaimed water not be used. The outward violation finding uses the consensus model `reclaimedPriority`: established only when both readings establish it, negated only when both negate it, and undetermined on disagreement or unresolved facts; neither reading is selected as the sole rule. | `reclaimed_priority_readA_iff`, `reclaimed_priority_readB_iff`, `reclaimed_priority_violation_iff`, `reclaimed_priority_consensus_negated_iff` |
| 793.6 | Where the use is in scope, compliant reclaimed water is not used, and compliant reclaimed water is unavailable, Reading A negates and Reading B establishes the violation, so the consensus result remains undetermined; both candidates have status unverified and are non-current. The “priority” duty is not modeled as an absolute ban on other water sources, and the interpretive divergence is not classified as a legislative defect. | `reclaimed_priority_consensus_unavailable_pending`, `priority_candidates_disagree` |
| 793.6 | “等用水” leaves an open residual category whose membership is assessed externally; an unresolved residual keeps the consensus result undetermined. | `other_use_open_iff` |

### Scope and boundaries

- This topic covers only Articles 784, 786(3), 788(1), 793(3) and 793(6). Articles 782, 783, 785, 787, 789, 790 and 791, Article 788(2), and the remaining paragraphs of Article 793 are not developed here.
- Article 792 refers water abstraction licensing and paid use to the Water Law; this module does not make substantive judgments for the referred law.
- Reasonable flow, reasonable level, natural purification capacity, scientific demonstration, full consideration of ecological water needs and compliance with standards are open concepts requiring external assessment; the models do not set uniform numeric thresholds, ratios or checklists.
- The module does not address administrative competence, distribution networks, water quotas, legal liability or penalties, nor does it determine the validity of approvals or plans.
- Repealed standalone statutes replaced by the Code are not formalized here; earlier models of those statutes serve only as historical comparison.
- No new legislative defect is claimed in this module; open concepts and interpretive differences are treated as `interpretiveGap` pending review, not inflated into legal gaps.

### Points for legal review

1. Whether maintaining the natural purification capacity in Article 784 is a separate duty or the purpose of the reasonable flow/level requirements.
2. Whether the Article 793(6) priority duty requires compliant reclaimed water to be actually available (Readings A and B are both preserved as unverified candidates, and the consensus model stays undetermined where compliant reclaimed water is unavailable and other water is used), and whether partial, mixed or backup use satisfies priority.
3. The open scope of “等用水” and whether local rules or technical standards may specify it.
4. Which authority determines the Article 786(3) exceptions and the criteria for “special drought year” and “major emergency”.
5. How “scientific demonstration” in Article 788(1) connects with the water-resources argumentation system in Article 788(2).

This module provides source binding, models and local theorem proofs. The outward Article 793(6) violation finding now uses the consensus of the two candidate readings, staying undetermined on disagreement or unresolved facts. Quotations were checked verbatim against the anchor named above, but independent legal review and full semantics-architecture verification remain pending; no claim is made that independent review or full CI has passed.
