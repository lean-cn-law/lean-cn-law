## Anti-Telecom Fraud Law Art. 49: application of related laws

[Anti-Telecom and Online Fraud Law of the PRC, Article 49](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01).

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws` · namespace `CnLaw.Semantics.AntiTelecomFraud.RelatedLaws`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Referral trigger | An anti-fraud management or liability matter and a gap in this law. | `art49_related_laws_iff`, `art49_related_laws_negated_iff`, `art49_related_laws_edges` |
| Candidate for review | The trigger and the matter, time and relevance checks must hold. Missing candidates do not cancel referral. | `art49_candidate_iff`, `art49_candidate_negated_iff`, `art49_gap_without_target`, `art49_no_gap`, `art49_candidate_edges`, `art49_record_edges` |

Assuming this law governs the matter, first ask whether it concerns anti-fraud management or liability and whether this law leaves it unregulated. When both facts hold, supplementary reference is required even before a target is selected. An existing rule in this law excludes only the Article 49 route.

Check one candidate per matter and date. Cybersecurity, personal information protection, anti-money laundering and other laws can be queried separately. Each candidate carries an instrument, edition key, article and externally supplied validity interval. The first day is included and the end date is excluded. An open end records no termination date. A missing candidate, missing identifiers, invalid dates or an invalid interval leave the candidate check unresolved. A different matter or a date outside the interval excludes this candidate. Otherwise relevance remains to be checked. The overall result also requires the referral trigger. A negative prerequisite defeats the conjunction.

The scope of the matter, the gap, the text, its version and validity period require external verification. The query presupposes that this law applies. It does not register a version history for another statute or decide substantive requirements or transitional rules.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第049条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-related-laws.json`](../../../../data/semantic_coverage/anti-telecom-fraud-related-laws.json).
