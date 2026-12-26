## Registration, business names and licences of sole proprietorships

Module `CnLaw.Semantics.CivilCommercial.SoleProprietorship.RegistrationPenalties`, namespace `CnLaw.Semantics.SoleProprietorship.RegistrationPenalties`. [Lean model](../../../../CnLaw/Semantics/CivilCommercial/SoleProprietorship/RegistrationPenalties.lean)

[PRC Sole Proprietorship Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_519614134f3c4afa9d7cd373b5491fdb.html) (cn_03_014), adopted on 1999-08-30 and effective from 2000-01-01. See the [official catalogue](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html).

| Provision | Consequences and limits | Theorems |
| --- | --- | --- |
| Art. 33 | False documents or other deception must have secured unlawful registration. Correction and a fine capped at RMB 5,000 apply. Serious cases also entail revocation. | `fraud_report`, `fraud_revocation` |
| Art. 34 | Unlawful use of a name differing from the registered name triggers correction within a specified period and a fine capped at RMB 2,000. No duration is specified here. | `mismatch_report`, `mismatch_fine` |
| Art. 35 | Paragraph 1 covers alteration, leasing or transfer. Correction, confiscation of illegal gains and a fine capped at RMB 3,000 apply, with revocation in serious cases. | `misuse_report`, `misuse_confiscation` |
| Art. 35 | Under paragraph 2, forgery entails suspension, confiscation of illegal gains and a fine capped at RMB 5,000. Criminal liability requires a crime. RMB 3,000.01 exceeds only the first paragraph’s ceiling. | `forgery_report`, `forgery_crime`, `different_caps` |

Amounts use fen and include the ceiling. The fine trigger and the ceiling test are separate. Zero is only a numerical input. Pending seriousness or criminality leaves established basic consequences intact. A false conjunct defeats conjunction and a true alternative suffices for disjunction. Each paragraph is assessed independently. The extracted actor label adds no personal status requirement. Competing rules, exemptions, actual amounts, calculation of gains and criminal adjudication remain outside scope.
