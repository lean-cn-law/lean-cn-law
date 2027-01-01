## Community Corrections Law Art. 58: continuation of minor rules after turning 18 during correction

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 58: if a minor subject turns 18 during community correction, the relevant provisions on minor community correction continue to apply.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation` · namespace `CnLaw.Semantics.CommunityCorrections.AgeEighteenContinuation`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Article 58 duty | A minor turns 18 during community correction. | `art58_continuation_iff`, `art58_continuation_negated_iff`, `art58_continuation_edges` |
| Performance and breach | Assess implementation separately once the duty is triggered. | `art58_performance_iff`, `art58_performance_negated_iff`, `art58_performance_edges` |
| Age comparison only | Compare completed years with 18. This is not a separate coverage claim. | `art58_eighteen_age_threshold_iff`, `art58_eighteen_age_threshold_edges` |

The person must have been a minor subject to community correction and must have turned 18 during that period. Both conditions together trigger the duty to continue applying the rules for minors. A negative finding on either rules out the trigger. Other combinations remain undetermined. The dates, period and actual performance require external evidence.

Performance requires both a duty and continued application. A breach requires a duty and confirmed non-application. Neither is established when the duty is ruled out. Present age alone cannot establish when the person turned 18 relative to the correction period.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第058条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-age-eighteen-continuation.json`](../../../../data/semantic_coverage/community-corrections-age-eighteen-continuation.json).
