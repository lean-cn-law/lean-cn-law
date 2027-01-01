## Anti-Telecom Fraud Law Art. 3: territorial and personal scope

[Anti-Telecom and Online Fraud Law of the PRC, Article 3](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01).

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope` · namespace `CnLaw.Semantics.AntiTelecomFraud.Scope`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Paragraph 1 | Conduct in the PRC or conduct abroad by a PRC citizen. A negative result excludes only this paragraph. | `art3_scope_iff`, `art3_scope_negated_iff`, `art3_scope_edges` |
| Paragraph 2 | A party outside the PRC targets the PRC or assists others doing so. | `art3_outside_party_iff`, `art3_outside_party_negated_iff`, `art3_outside_party_edges` |
| Article 3 | Three-valued union. After paragraph 1 is excluded, paragraph 2 determines the result. | `art3_overall_scope_iff`, `art3_overall_scope_negated_iff`, `art3_after_first_excluded`, `art3_overall_scope_edges` |

Paragraph 1 covers telecom or online fraud committed in the PRC and such fraud committed abroad by a PRC citizen. Paragraph 2 addresses organizations or individuals outside the PRC who target the PRC with such fraud or provide products, services or other assistance to others doing so.

Citizenship, the place of conduct and the location of the party are distinct findings. `isPrcCitizen` concerns citizenship in paragraph 1. `organizationOrIndividualOutsidePrc` concerns location in paragraph 2. For the same incident, either paragraph can establish a route under Article 3. Both must be negative to exclude the article. If neither is positive and one remains undetermined, the overall result is undetermined.

The combined result concerns scope only. Paragraph 2 directs the authorities to handle the matter and pursue liability under the relevant provisions. Specific penalties, criminal liability and enforcement require separate findings.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第003条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-scope.json`](../../../../data/semantic_coverage/anti-telecom-fraud-scope.json).
