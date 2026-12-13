## Constitutional powers, grant evidence and directors’ terms

These models use the Constitution adopted on 4 December 1982 as amended on 11 March 2018. Article 52 of the 2018 amendment inserted the section on supervision commissions and renumbered the courts provisions. [Constitution](https://www.cac.gov.cn/2018-03/22/c_1122572643.htm) · [Amendment](https://www.cac.gov.cn/2018-03/11/c_1122521245.htm)

| Provision | Reusable declarations | Evidence required separately |
| --- | --- | --- |
| Art. 67 items 1 and 4 | `holdsArt67Function_iff` identifies the body. `statutoryInterpretation_iff` distinguishes interpreting statutes from interpreting the Constitution and supervising its implementation. | Procedure, effective date and legal effect of a particular instrument. |
| Art. 89 item 18 | `assessArt89Grant` checks the decision ID, grantor, grantee and requesting actor and preserves the kernel decision. `art89AdjustmentEvidence` checks the grantor and State Council identity on a kernel adjustment or suspension decision for a specific matter, territory and date. `art89OtherPower_established_iff` characterizes positive evidence. | The grant instrument and its application to the case. Missing evidence stays undetermined. A caller may supply evidence from another verified route. |
| Art. 124 | `amendmentDateBoundary` and `courtRenumbering` check edition selection and paragraph history. `nationalTerm_iff` and `localTerm_iff` relate the director’s term to the corresponding congress’s term. The national director also faces a two-consecutive-term limit. | Appointment history, consecutive term count, the congress’s term and the legal basis of any specific supervisory measure. These theorems establish only the term condition. |

Import `CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers` or `CnLaw.Semantics.Constitutional.Constitution.SupervisionCommissions`. Run the independent extraction checks with `lake build CnLawNormVerify.ConstitutionSemantics CnLawNormVerify.SupervisionCommissionHistory`.
