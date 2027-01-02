## Criminal Law Art. 452: supplementary provisions (effective date and repeal/retention of listed decisions)

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 452: this Law takes effect on October 1, 1997. The regulations, supplementary provisions and decisions enacted by the Standing Committee of the National People's Congress and listed in Attachment 1 of this Law, which have been incorporated into this Law or are no longer applicable, are repealed from the effective date of this Law. The supplementary provisions and decisions listed in Attachment 2 of this Law are retained; among them, provisions on administrative penalties and administrative measures remain valid, while provisions on criminal liability have been incorporated into this Law and this Law applies from the effective date.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryProvisionsCrime` · namespace `CnLaw.Semantics.CriminalSupplementaryProvisions`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 452 para. 2 (repeal of Attachment 1 decisions) | Listed in Attachment 1 ∧ incorporated into this Law or no longer applicable → repealed from the effective date. | `art452_attachment_one_repeal_iff`, `art452_attachment_one_repeal_negated_iff`, `art452_attachment_one_repeal_edges` |
| Article 452 para. 3 (retention of Attachment 2 decisions) | Listed in Attachment 2 → retained. | `art452_attachment_two_retention_iff`, `art452_attachment_two_retention_negated_iff`, `art452_attachment_two_retention_edges` |
| Article 452 para. 3 (administrative penalty provisions remain valid) | Listed in Attachment 2 ∧ administrative penalty or measure provisions → remain valid. | `art452_attachment_two_administrative_iff`, `art452_attachment_two_administrative_negated_iff`, `art452_attachment_two_administrative_edges` |
| Article 452 para. 3 (criminal liability provisions apply this Law) | Listed in Attachment 2 ∧ criminal liability provisions incorporated into this Law → this Law applies from the effective date. | `art452_attachment_two_criminal_iff`, `art452_attachment_two_criminal_negated_iff`, `art452_attachment_two_criminal_edges` |

**Outside this module.** The effective-date sentence (October 1, 1997) is a fixed date fact with no input condition and is not modeled; the specific lists in Attachments 1 and 2, and the assessment of “incorporated or no longer applicable”, “administrative penalties and measures” and “criminal liability” — all determined by external norms or facts.

**Scope note.** Paras. 2 and 3 are two-way conjunctions; retention of Attachment 2 decisions is a single-condition rule. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryProvisionsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryProvisionsCrime.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第452条.md`; national coverage entries are in [`data/semantic_coverage/criminal-supplementary-provisions.json`](../../../../data/semantic_coverage/criminal-supplementary-provisions.json).
