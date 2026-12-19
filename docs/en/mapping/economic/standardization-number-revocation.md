---

## PRC Standardization Law: numbering duties and revocation-of-number linkage

[PRC Standardization Law](https://flk.npc.gov.cn/) (amended 2017-11-04, effective 2018-01-01; national skeleton `law_id` `cn_05_007`; checked 2026-12-15).
Module `CnLaw.Semantics.Economic.Standardization.NumberRevocation`, theorem prefix `CnLaw.Semantics.Standardization`. Claimed in [legal-review Issue #445](https://github.com/lean-cn-law/lean-cn-law/issues/445).

| Provision | Scenario checked and result | Public theorems |
| --- | --- | --- |
| Art. 24 | Existence of a standard triggers the duty to number it under the numbering rules; the duty to formulate and publish those rules lies only with the State Council standardization administration. | `numberingRule_iff` |
| Art. 34 | Where a qualifying agency fails to number, review or file a standard, the State Council standardization administration must require an explanation and set a correction deadline. | `explainAndCorrect_iff` |
| Art. 39(2) | Where a social-group or enterprise standard violates Art. 21(1) or Art. 22(1) and is not corrected, a provincial-or-higher department abolishes the standard and publishes notice. | `standardAbolition_iff` |
| Art. 40(1) | Where an agency standard is not numbered or filed and is not corrected under Art. 34, the text provides both revocation of the number and public abolition of an unfiled standard, plus discipline. | `agencyStandardRemedy_iff` |
| Art. 42 | Distinguishes "never numbered" from "numbered irregularly"; after the deadline, revocation is triggered, but in the never-numbered case no number exists as an object to revoke, and the text supplies no alternative standard-abolition route; all interpretive candidates await legal review. | `numberRevocation_iff`, `neverNumbered_noObject`, `neverNumbered_beforeDeadline`, `readings_diverge_on_irregular`, `numberRevocation_examples`, `candidates_all_unverified`, `candidate_interpretations_disagree` |

Synthetic regressions hold other facts fixed while changing existence of a number, expiry of the correction deadline, correction, and failure to file: never-numbered plus overdue yields `noObjectBranch`; numbered plus overdue yields executable revocation; before expiry or after correction revocation is not triggered; undetermined number status remains undetermined. Art. 40's unfiled-standard route is modelled as a systematic contrast to Art. 42.

Three-valued `FactStatus` represents external facts; unknown states are not forced to true or false. Whether a standard was never numbered or irregularly numbered, the dates of orders and correction, the specific agency, and the existence of other companion rules are external facts. The model does not decide technical numbering rules, calculate fines, or classify `noObjectBranch` as a legislative defect, an interpretive gap, or deliberate legislative leave. Whether Art. 42 has a normative linkage gap when there is no number to revoke, and whether companion interpretation or amendment should specify abolition/public invalidation, **awaits legal review**; no candidate is in the current rule set.
