---

## Rulemaking and commencement under the supplementary provisions of the Education Law

Based on Arts. 84–86 of the [Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html), as amended for the third time on 29 April 2021, [effective 30 April 2021](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html).

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.SpecialSchoolsAndCommencement`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 84(1) | For military school education, check both the Central Military Commission as rulemaker and adherence to the principles of the Education Law. | `military_test`, `authority_alone_insufficient` |
| Art. 84(2) | The State Council makes separate provisions for religious school education. A different rulemaker alone cannot establish a mismatch if scope is open. | `religious_test`, `separate_rule_matters` |
| Art. 85 | For an overseas organization or individual running a school or engaging in joint school operation in China, check whether the State Council made the measures under this article. | `measures_scope`, `measures_mismatch` |
| Art. 85 | A location outside China or mere exchange falls outside this article. Uncertainty about the rulemaker leaves the scope finding intact. | `activity_and_territory` |
| Art. 86 | Compare a valid date separately with the start of the original law and that of the third amending decision. An earlier date gives No. The start date itself and later dates give Yes. | `valid_date`, `valid_date_before` |
| Art. 86 | A missing or invalid date leaves both comparisons open. | `date_missing_or_invalid` |
| Art. 86 | The original law commenced on 1 September 1995. The third amending decision took effect on 30 April 2021. Both comparisons include the day itself. | `two_starts` |
| Arts. 84, 85, 86 | Check the edition and order of four source locations, keeping the two paragraphs of Article 84 separate. | `provision_order` |
