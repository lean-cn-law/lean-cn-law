---

## Science and Technology Popularization Law, Arts. 49, 50, 55 and 57 — popularization preferences and benefit recovery

[PRC Science and Technology Popularization Law](https://flk.npc.gov.cn/), as revised and effective on 25 December 2024 (`cn_06_017`; checked 15 December 2026).
Module `CnLaw.Semantics.Social.Science.BenefitRecovery`, theorem namespace `CnLaw.Semantics.ScienceBenefitRecovery`.
Linked to [legal review claim #446](https://github.com/lean-cn-law/lean-cn-law/issues/446).

| Provision | Scenario and result | Public theorems |
| --- | --- | --- |
| Art. 49(2), Art. 50 | Donating property to science popularization, investing in science museum or facility construction, and lawful tax relief are all forms of science-popularization policy support; any one suffices. | `preferenceSupport_iff` |
| Art. 55 | Obtaining science-popularization policy support by fraud triggers both an order to return the relevant money or goods within a time limit and discipline; serious circumstances additionally trigger a period ban on applying for such support. | `response55_spec`, `response55_ban_iff`, `severity_only_affects_ban` |
| Art. 55 | Where fraud is established but only non-monetary preferences were obtained, with no cash or goods, no locatable object exists for the literal phrase “relevant money or goods”; this is a literal check, not a defect finding. | `literal_order_without_cash_goods` |
| Art. 55 | Compares three parallel readings of “relevant money or goods”: received cash and goods only, including tax savings, and additionally covering qualification or land support. All are `unverified`, do not enter the current rule set, and diverge on distinct synthetic cases. | `recoveryCandidates_disagree_and_pending` |
| Art. 57 | On fraud in obtaining commendations or awards, the awarding department or unit revokes the honor, reclaims medals and certificates, recovers bonuses and other material rewards, and imposes discipline, serving as a comparison for non-monetary benefit treatment in Art. 55. | `award57_spec` |

Model boundary: the supplied skeleton text for Arts. 55 and 57 contains only the consequence sentences and not the specific violating circumstances; the model treats a legally established fraudulent obtaining of science-popularization policy support or awards as an external fact and does not invent statutory text. The scope of recovery for non-monetary preferences remains three parallel candidate readings, all `unverified` and excluded from the current rule set; none is classified as a legislative defect, interpretive gap or constructive leave. All theorems are anti-false-positive checks, not defects entered into the ledger, and await legal review. Independent Norm comparison and legal review remain pending.
