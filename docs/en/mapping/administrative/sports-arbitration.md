---

## Sports Law · Subject matter, internal remedies and proceedings to set aside an award

The [PRC Sports Law](https://www.sport.gov.cn/n10503/c24405484/content.html)
(`cn_04_025`) was revised on 2022-06-24 and took effect on 2023-01-01 under Article 122.
The [module](../../../../CnLaw/Semantics/Administrative/Sports/Arbitration.lean)
uses `CnLaw.Semantics.Sports.Arbitration`. Assess each contested matter separately, including in mixed claims. A fact can be established, negated or undetermined.

| Provision | Question | Proofs |
|---|---|---|
| Art. 92(1)–(2) | Is this a covered management decision challenge, a dispute over athlete registration or transfer, or another dispute arising in competitive sports? Either an arbitrable dispute under the Arbitration Law or a labour dispute under the Labour Dispute Mediation and Arbitration Law takes the matter out of scope. | `scope_iff`, `outside_iff` |
| Art. 92(1) | Is there a valid basis for applying? The list of possible bases is open. A missing basis alone cannot establish an out-of-scope subject matter. | `application_iff`, `missing_basis` |
| Arts. 95(2) and 92 | The absence of an internal mechanism or its failure to act in time supplies the internal-remedy ground. Keep that ground separate from the route supported by both provisions. | `internal_ground_iff`, `fallback_iff` |
| Arts. 98(1)(ii) and 92 | An award covering a matter outside Article 92 raises a scope issue for review. | `concern_iff`, `exclusion_across_stages` |
| Art. 98(2)–(3) | Check grounds verified by the court through a collegiate panel or its finding of a public interest violation. Test the notice to rehear and stay separately from resumption of the proceedings. | `vacatur_iff`, `review_steps_iff` |

**Synthetic comparison.** Assume a dispute over athlete registration, no Arbitration Law exclusion, a valid basis for applying and an existing internal mechanism that failed to act in time. The final column additionally assumes that the award decided this matter.

| Statutory labour dispute | Art. 92 scope | Joint support under Arts. 92 and 95 | Art. 98 scope issue based on Art. 92 |
|---|---|---|---|
| No | Within | Yes | No |
| Unresolved | Unresolved | Unresolved | Unresolved |
| Yes | Outside | No | Yes |

For a challenge under Article 92(1)(i), verify the decision maker, governing rules, action and resulting dispute. Classify exclusions under the applicable editions of the referenced statutes. Party identity alone is insufficient. Even without a separate agreement, check organisational statutes, event rules and other applicable bases. If no internal mechanism exists but the basis is unknown, the internal ground holds while joint support stays unresolved. Reliance on Article 95 alone requires separate review. For a timely but contested outcome, check Article 96 separately.

**Procedural stages.** A scope issue needs judicial verification. At the merits stage under Article 98(2), with no stay in effect, a judicial finding of a public interest violation suffices even if excess of scope is unresolved and other grounds are negated. Separately, if the court accepts the application and considers rehearing feasible, it must notify the tribunal and stay proceedings. Where the stay is unverified, refusal by the tribunal still leaves resumption unresolved. A confirmed stay under this paragraph and a refusal require resumption. The ultimate disposition remains separate.

Compare Arts. 3, 11–15 and 61 of the [Sports Arbitration Rules](https://www.sport.gov.cn/gdnps/files/c26011408/26015072.pdf) (General Administration of Sport Order No. 30, effective 2023-01-01). Delay requires a case-specific finding. Rule 14 also calls for checking application conditions. A basis for applying does not guarantee acceptance. Deadlines under Articles 96 and 98, court jurisdiction and special procedure are outside scope. Rehearing during proceedings under Article 98(3) leaves fresh applications or litigation after annulment open. [Existing lead 30](../../../../reports/national_300_semantic_audit/04_administrative.md#L392) (`3633d3080395`) remains under review.
