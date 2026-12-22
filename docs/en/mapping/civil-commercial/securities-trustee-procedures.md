## When a bond trustee may represent the same holders in two proceedings

Module `CnLaw.Semantics.CivilCommercial.SecuritiesInvestor.ProtectionRemedies`, namespace `CnLaw.Semantics.SecuritiesInvestor.TrusteeMandates`.

Article 92(3) of the Securities Law of the People’s Republic of China (`cn_03_013`, revised on 2019-12-28, effective from 2020-03-01). See the [fixed text](../../../../CnLawNational/N/CivilCommercial/S013/Part002.lean#L52) and the [common conditions for trustees](securities-investor-remedies.md). Results are ordered by civil litigation, then liquidation.

| Provision | Conditions and result | Theorem |
| --- | --- | --- |
| 92(3) | If the issuer fails to pay bond principal and interest on time, all or some holders may entrust the trustee. For each proceeding, check whether the mandate accepted for those holders covers initiating or joining it in the trustee’s own name. A mandate covering litigation and expressly excluding liquidation yields yes for litigation and no for liquidation. | `securities_trustee_by_procedure` |

Both results remain undetermined unless trustee status is established. Once trustee status is established, timely payment or the confirmed absence of authority for a proceeding yields no for that proceeding. A yes requires both default and authority. All other cases remain undetermined. Disputed authority requires verification. The model does not require separate documents or decide whether a court will accept the case or how it affects holders who gave no mandate.
