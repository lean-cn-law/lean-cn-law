---

## Hazardous Chemicals Safety Law · Article 124 prohibition for undetermined hazards and liability linkage

[PRC Hazardous Chemicals Safety Law](https://flk.npc.gov.cn/) (effective 2026-05-01, current text `cn_06_030`, checked 2026-12-15).
Module `CnLaw.Semantics.Social.HazardousChemicals.LiabilityLink`, namespace `CnLaw.Semantics.HazardousChemicals`. Tracks [legal review claim #446](https://github.com/lean-cn-law/lean-cn-law/issues/446).

| Provision | Rule and scope of proof | Public theorems |
|---|---|---|
| Art. 124(1) | Where hazard characteristics are undetermined, the State Council emergency-management, ecology/environment and health departments respectively organize appraisal of physical hazards, ecological hazards and toxicology; directory adjustment follows Art. 3(2). | `assessment_spec` |
| Art. 124(2) | Where hazard characteristics are undetermined, no entity or individual may engage without authorization in production, storage, use, operation, transport and similar activities. Any one of the five activities plus undetermined hazards and lack of authorization establishes the prohibition. | `prohibition_iff`, `prohibition_boundaries` |
| Art. 120 | Conduct violating this Law that constitutes public-security violation or a crime links respectively to public-security punishment or criminal liability. | `article120_spec` |
| Art. 124 (liability linkage) | This Law's administrative liability channel is limited to externally assessed applicability of Arts. 98 and 100; other statutes and public-security/criminal liability are assessed separately. The text of Arts. 98 and 100 is not supplied in the topic file. | `liabilityLink_spec`, `prohibition_without_liability_link` |
| Art. 124 (candidate readings) | Textual liability-link gap and external-statute supplementation are recorded as candidates, both `unverified`, diverging where the prohibition holds while every liability channel is negated. | `liability_candidates_unverified_and_disagree` |

**Synthetic comparison** Where none of the five activities occurs, the prohibition is not triggered. Unknown hazard status or unknown authorization remains undetermined. Where the prohibition holds but the conduct falls within neither Art. 98 nor Art. 100, and there is no other statutory basis, public-security violation or crime, both this Law's administrative channel and external/criminal channels fail.

**Pending review** The texts of Arts. 98 and 100, other special statutes and supplementary interpretations are not supplied in the topic source and are external facts only; no provisions are fabricated. Whether the missing linkage between the Art. 124(2) prohibition and administrative liability is a legislative defect, interpretive gap or deliberate leave, and whether other norms fill it, requires legal review. Both candidate readings are `unverified` and outside the current rule set. Defect-prevention only; not entered as a defect; pending legal review.
