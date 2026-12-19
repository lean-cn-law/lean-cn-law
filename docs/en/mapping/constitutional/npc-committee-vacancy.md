---

## National People's Congress Organization Law · Presiding and filling a special committee chair vacancy during recess

[PRC Organization Law of the National People's Congress](https://flk.npc.gov.cn/) (effective 2021-03-12, current text `cn_02_006`, checked 2026-12-15).
Module `CnLaw.Semantics.Constitutional.Organization.CommitteeVacancy`, namespace `CnLaw.Semantics.CommitteeVacancy`. Tracks [legal review claim #442](https://github.com/lean-cn-law/lean-cn-law/issues/442).

| Provision | Rule and scope of proof | Public theorems |
|---|---|---|
| Art. 34(3) | During a plenary session the chair, vice chairs and members are nominated by the Presidium and voted by the Congress. During recess the Standing Committee's appointment/removal power covers only vice chairs and members. | `plenaryElectable_iff`, `recessAppointable_iff`, `chair_open_in_recess` |
| Art. 34(3) | Where a chair seat is vacant during recess, this model supplies no fill route. A plenary-session fill requires a vacancy, nomination by the Presidium from among the deputies, and a vote by the Congress. | `recess_no_fill`, `plenary_fill_iff` |
| Art. 36(1) | The chair presides over committee meetings and work; vice chairs only assist. A vice chair's availability does not create statutory presiding authority. | `viceChair_does_not_authorize_presiding` |
| Arts. 34(3), 36(1) | A chair vacancy during recess leaves neither an Art. 34 fill route nor Art. 36 statutory presiding authority. Candidate readings are recorded side by side. | `recess_vacancy_deadlock`, `vacancy_candidates_unverified_and_disagree` |

**Synthetic comparison** A chair seat can be filled by a plenary vote, but lies outside the Standing Committee's recess appointment/removal scope. During recess, even if a vice chair is available and a filling vote is ready, Art. 34 supplies no fill route and Art. 36 statutory presiding authority does not arise.

**Pending review** Art. 24 expressly provides an acting mechanism for a vacant chair of the Standing Committee, while Art. 36 has no equivalent for special committees. Two candidate readings — strict text and analogy to Art. 24 / temporary vice-chair presiding — are recorded side by side through `Interpretation.Candidate`, both marked `unverified` and excluded from the current rule set. Whether this is a legislative defect, interpretive gap or deliberate leave requires legal review; no characterization is asserted here. Defect-prevention only; not entered as a defect; pending legal review.
