## Does the absence of creditor revocation establish that an act is binding?

Module `CnLaw.Semantics.CivilCommercial.Contracts.CreditorRevocation`, namespace `CnLaw.Semantics.CreditorRevocation`.

The [Civil Code](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html) took effect on 1 January 2021. Under [Article 542](../../../../corpus/civil_code_contracts.md), an act that has been revoked lacks binding force from the outset. Other grounds still require examination where the act has not been revoked.

The [revocation model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/CreditorRevocation.lean) and its underlying function now return an optional Boolean. Callers should preserve the distinction below.

| Established facts | Article 542 result | Proofs |
| --- | --- | --- |
| An effective judgment revoked the debtor's act affecting the realization of the claim | `some false`, no binding force from the outset | `art542_revoked_act_void_ab_initio` |
| No revocation | `none`, no conclusion under this article. No input confirms binding force | `art542_effect_scope` |
| No revocation, but the parties colluded maliciously to harm the creditor's lawful rights | Article 542 remains silent. Article 154 establishes invalidity and Article 155 establishes the absence of binding force from inception | `art542_unrevoked_collusion` |
| Collusion established, with only the harm evidence changed | Established, unresolved and excluded harm respectively establish, leave open and exclude the Article 154 ground | `art542_collusion_controls` |
| Check the sources used by the rules | Match the edition, article and paragraph for Arts. 538–542 and Arts. 42 and 45 of the interpretation on contracts | `revocation_source_locations` |

[Articles 154 and 155](../../../../corpus/civil_code_general.md) use the [existing invalidity model](civil-invalid-consequences.md). Excluding this form of collusion leaves other invalidity grounds open. Filing suit, expiry of a period or satisfying the prerequisites for revocation alone cannot establish actual revocation.
