---

## Ecology and Environment Code · Core rules on protected natural areas (Arts. 859, 861, 864, 867 and 868)

The *Ecology and Environment Code of the PRC* (`cn_07_001`) took effect on 2026-08-15. This topic models the texts of Articles 859, 861, 864, 867 and 868 as found in the in-repo national skeleton `CnLawNational/S/Ecology/S001/Part007.lean` and the source anchor `lexifina/china-law@8cfb75cfc5`; quotations use the indicated paragraphs of that edition. Module `CnLaw.Semantics.Ecology.EcologicalCode.NatureReserves`, namespace `CnLaw.Semantics.Ecology.EcologicalCode.NatureReserves`. Coverage registration: `data/semantic_coverage/ecology-code-nature-reserves.json`.

The models use the three-valued `FactStatus`: established, negated and undetermined. For prohibitions, `established` means the prohibition condition is triggered (not that the conduct is lawful). For authorizations, `established` means the statutory authorization preconditions are met; it neither requires exercise nor turns the absence of authorization into a prohibition. Open concepts, external-law content and unverified facts are not supplied by the model.

| Provision | Question and result | Theorem |
| --- | --- | --- |
| Art. 859(1) | National parks, nature reserves and nature parks form the descending sequence of the three categories. The enumeration mapping covers the three express names; national/provincial subdivision is outside this model as noted. | `classification_order` |
| Art. 859(3) | Where two protected natural areas both exist and their scopes overlap, the prohibition condition is established, with no exception by category. If either area is absent or there is no overlap, it is negated; unresolved facts stay undetermined. | `overlap_prohibition_iff` |
| Arts. 861(2)–(3) | The core-area condition for national parks is a disjunction of two grounds; for nature reserves, of six grounds (including “other areas requiring key protection” as an external finding). Where negated, the paragraph places the area in the general control area. | `core_area_conditions` |
| Art. 861(4) | Nature parks are managed as general control areas unless otherwise provided by law or regulation, in which case that provision governs. The model outputs the status of the default rule and the proviso separately; both stay undetermined when the proviso is unresolved. | `nature_park_management` |
| Art. 864(2) | Where all five conditions hold—general control area, accordance with regulations, designation of an appropriate area, necessary auxiliary facilities and equipment, and use for listed public services—the authorization precondition is met. “May” is discretionary authorization, not a duty to provide; the open “etc.” is not closed. | `facility_authorization_iff` |
| Art. 864(3) | Where a visit, tourism or similar project is opened inside a protected natural area and is inconsistent with protection objectives, the prohibition condition is established. Failure to obtain Art. 864(2) authorization does not equal inconsistency; unresolved open concepts stay undetermined and are not presumed permitted. | `inconsistent_project_prohibition` |
| Art. 867(2) | For a national park boundary marker and an act that occurs, damaging, altering or obstructing it triggers the prohibition; removing or moving it additionally requires absence of authorization (“unauthorized”). Authorization affects only removal and moving. The literal reading limits “unauthorized” to removal and moving, pending legal review. | `boundary_marker_prohibition` |
| Art. 868 | Where a national park or nature reserve has an area with obvious seasonal variation, scientific demonstration and no harm to ecological function, this article authorizes seasonal differentiated control measures; “may” does not impose a duty to adopt them. Nature parks are outside this authorization, which means only that this article does not authorize such measures, not that other lawful controls are prohibited. | `seasonal_control_permission` |

### Modeling boundaries

- Article 860(1) refers the establishment, name change, scope or control-zone adjustment of national parks to the *National Park Law of the PRC*; this module does not decide the referred law's substance. The Article 860 approval matters, the promotional/coordinating provisions in Articles 862 and 863, the construction/planning provisions in Articles 865 and 866, and the commercial-service provider provision in Article 869 are outside this decidable rule batch.
- The module covers classification, zoning, authorization preconditions and prohibition conditions only. It does not decide permits, supervision, administrative penalties, jurisdiction, ecological restoration or civil liability.
- Open concepts such as “obvious seasonal variation”, “ecologically fragile and in need of rest”, “other areas requiring key protection”, “necessary auxiliary facilities and equipment”, and “inconsistent with protection objectives” are external facts. Unresolved facts remain `undetermined`; gaps left to interpretation are not inflated into legal loopholes.
- “May” is uniformly modeled as discretionary authorization rather than duty or prohibition. Prohibitions are not expanded beyond their statutory wording.

### Points awaiting legal review

1. Whether “unauthorized” in Art. 867(2) qualifies only “removing” and “moving”. This model adopts that literal reading; another reading would change the scope of the authorization condition.
2. The Art. 861(4) proviso (“unless otherwise provided by law or regulation”) is exposed only as an external fact; the model does not decide norm hierarchy, order of application or the content of external law.
3. The open “etc.” in “visits, tourism and similar projects” and the criterion for “inconsistent with protection objectives” in Art. 864(3) are left to competent interpretation and case-specific determination.
4. The Art. 859(3) overlap prohibition is not limited to same-category or cross-category pairs; it is modeled for any two protected natural areas whose scopes overlap.
5. This topic has not undergone independent legal review, and no claim is made that full repository CI has passed.
