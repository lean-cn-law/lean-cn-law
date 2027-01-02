## Community Corrections Law Art. 44: certificate of release and notification

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 44: when a subject's term expires or they are pardoned, the institution shall issue a certificate of release and notify the community correction decision authority, the local people's procuratorate and the public security organ.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.CertificateAndNotice`, namespace `CnLaw.Semantics.CommunityCorrections.CertificateAndNotice`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 44 (certificate of release) | Term expires or pardoned ∧ issues certificate of release → certificate requirement satisfied. | `art44_certificate_issuance_iff`, `art44_certificate_issuance_negated_iff`, `art44_certificate_issuance_edges` |
| Article 44 (notification) | Term expires or pardoned ∧ notifies decision authority, procuratorate and public security → notification requirement satisfied. | `art44_release_notification_iff`, `art44_release_notification_negated_iff`, `art44_release_notification_edges` |

**Outside this module.** The assessment of “term expires or pardoned”, “certificate of release”, “decision authority, local procuratorate and public security organ” — all determined by external norms or facts.

**Scope note.** Both groups of rules in Article 44 are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CertificateAndNotice`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CertificateAndNotice.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第044条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-certificate-and-notice.json`](../../../../data/semantic_coverage/community-corrections-certificate-and-notice.json).
