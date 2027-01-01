# Territorial and personal scope: Anti-Telecom Fraud Law Art. 3

[中文](../../../topics/criminal/anti-telecom-fraud-scope.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Scope.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-scope.md)

[Anti-Telecom and Online Fraud Law of the PRC, Article 3](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01).

## Rule and limits

Paragraph 1 covers telecom or online fraud committed in the PRC and such fraud committed abroad by a PRC citizen. Paragraph 2 addresses organizations or individuals outside the PRC who target the PRC with such fraud or provide products, services or other assistance to others doing so.

Citizenship, the place of conduct and the location of the party are distinct findings. `isPrcCitizen` concerns citizenship in paragraph 1. `organizationOrIndividualOutsidePrc` concerns location in paragraph 2. For the same incident, either paragraph can establish a route under Article 3. Both must be negative to exclude the article. If neither is positive and one remains undetermined, the overall result is undetermined.

The combined result concerns scope only. Paragraph 2 directs the authorities to handle the matter and pursue liability under the relevant provisions. Specific penalties, criminal liability and enforcement require separate findings.

## Examples and boundaries

- A PRC citizen outside the PRC only helps another person commit fraud targeting the PRC. On the premise that the helper did not commit the fraud, paragraph 1 is negative for that person. Paragraph 2 and overall scope are positive. Changing citizenship alone leaves paragraph 2 unchanged.
- Suppose paragraph 1 is excluded and a party outside the PRC did not directly target the PRC. Uncertain assistance leaves Article 3 undetermined. Excluding assistance rules out both routes.

## Verification

`lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope`
