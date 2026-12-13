---

## Law on Guarding State Secrets · Duration, notice of changes and declassification

[PRC Law on Guarding State Secrets](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_4870c40a6f8249389684d03786d41639.html) (`cn_04_013`, second revision adopted 27 February 2024, effective 1 May 2024). The six statutory paragraphs quoted match lexifina/china-law@8cfb75cf in wording and punctuation.
Module `CnLaw.Semantics.Administrative.StateSecrets.Terms`, theorem prefix `CnLaw.Semantics.StateSecrets.Terms`. Facts may be established, negated or undetermined.

| Provision | Scope and boundaries | Theorems |
| --- | --- | --- |
| Arts. 14(1), 20(2) | Ordinary inclusive caps for 绝密, 机密 and 秘密 are 30, 20 and 10 years. Compare full anniversaries and any positive remainder. For 秘密, 9 years plus a fraction and exactly 10 years are within the cap. One day beyond 10 years exceeds it. A special rule displaces the ordinary test. Uncertain applicability leaves an apparent excess unresolved. Zero passes only the upper-bound test. | `grade_limits`, `exceeds_iff`, `exception_blocks`, `cap_edges` |
| Art. 20(4) | For a matter classified during decision-making and handling, an agency or unit that decides to disclose it for work needs triggers deemed declassification upon formal publication. The decision alone is insufficient. | `deemed_iff`, `publication_edges` |
| Art. 23(2) | A change in grade, duration or access scope requires timely written notice to recipients within scope. A term change alone suffices. | `noticeDue_iff`, `term_change_only` |
| Art. 24(2) | For a needed extension, the original classifying agency or unit or its superior agency decides. All three elements must be redetermined before original expiry. Completion at expiry, late completion or an omission fails this test. Unknown timing cannot establish compliance. | `extension_iff`, `unknown_completion`, `extension_edges` |
| Arts. 20(3), 24(2) and Art. 43(1) of the rules below | For an explicitly marked term, check expiry and review without extension by the original agency or unit. Reaching the specified time or satisfying the condition independently triggers automatic declassification without importing the first sentence’s review test. | `marked_iff`, `date_and_condition`, `trigger_edges` |

**Prior evidence and review.** [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) proved `CnLaw.Findings.NationalAudit.Administrative.secrets_art20_art24_date_and_condition_gap` (`97f03b48ff68`, registered once under Art. 24). The literal model omits dates and conditions. Article 43(1) of the [classification management rules](https://www.gjbmj.gov.cn/n1/2025/1212/c461457-40623278.html) (National Administration of State Secrets Protection Order No. 1 of 2025, effective 1 May 2025) expressly covers both. Review the earlier lead accordingly. It cannot establish that automatic declassification is unavailable today. Missing review evidence at expiry leaves the first sentence unverified. It establishes neither ongoing secrecy nor permission to disclose.

Article 19 of the [implementing regulations](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2024/art_8f6dddff03bf45eb907697833dab7eb9.html) (effective 1 September 2024) addresses counting from issuance or notification. The model leaves the start date, necessity, early release, long-term and unmarked cases, approval for cumulative excess under Art. 38 of the rules and delivery before expiry under Art. 41 outside the calculation. Please review the effect of missing review evidence and the recipients of notice when access scope changes.
