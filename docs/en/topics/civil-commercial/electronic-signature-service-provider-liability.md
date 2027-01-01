# Liability of certification service providers and the ten-year prohibition

[中文](../../../topics/civil-commercial/electronic-signature-service-provider-liability.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/ServiceProviderLiability.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-service-provider-liability.md)

[Electronic Signature Law of the PRC, Article 31](https://www.miit.gov.cn/jgsj/zfs/fl/art/2022/art_e3f623f70c23497e88a941170093446a.html) (`cn_03_019`, amended 2019-04-23).

## Rule and limits

First check the three alternatives of failing to follow certification rules, failing to preserve certification information properly or committing another unlawful act. Separate conditional checks cover a corrective order, revocation following failure to correct on time, the statutory ban period, and announcement and notice after revocation. A measure being required does not prove that it occurred.

In the revocation scenario following a failure to correct under this article, the input counts only the years prescribed by Article 31 for the supervisors directly in charge and other directly responsible personnel. Exactly ten years matches. Nine shortens the term and eleven exceeds it. The model leaves start and end dates, actual professional activity and restrictions under other legal grounds outside scope.

The duration check is conditional. Excluding revocation under this article or reporting exactly ten years satisfies the conditional. Only established revocation and a duration other than ten refute it. Satisfaction alone establishes neither revocation, an active ban nor compliance in practice.

## Examples and boundaries

- With revocation established, 9, 10 and 11 years give negative, positive and negative results. The general theorem covers all natural numbers.
- If revocation is unresolved, the results for 9 and 11 years remain unresolved. A 10-year duration matches even though revocation is still unverified.
- When revocation is established but announcement and notice have not both been completed, the notice requirement fails independently of the duration check.

## Verification

`lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`
