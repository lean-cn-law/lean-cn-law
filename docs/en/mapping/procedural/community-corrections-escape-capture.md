## Community Corrections Law Art. 50: pursuit and assistance for escaping subjects

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 50: if a subject whose suspension or parole has been revoked or who has been decided to be re-incarcerated escapes, the public security organ shall pursue and capture them, and the community correction institution, relevant units and individuals shall assist.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.EscapeCapture`, namespace `CnLaw.Semantics.CommunityCorrections.EscapeCapture`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 50 (public security pursuit) | Subject escapes ∧ public security organ pursues → pursuit requirement satisfied. | `art50_capture_iff`, `art50_capture_negated_iff`, `art50_capture_edges` |
| Article 50 (assistance) | Subject escapes ∧ institution, relevant units/persons assist → assistance requirement satisfied. | `art50_assistance_iff`, `art50_assistance_negated_iff`, `art50_assistance_edges` |

**Outside this module.** The assessment of “revocation of suspension or parole”, “decided re-incarceration”, “escape”, “pursuit” and “relevant units and individuals” — all determined by external norms or facts.

**Scope note.** Both groups of rules in Article 50 are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EscapeCapture`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EscapeCapture.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第050条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-escape-capture.json`](../../../../data/semantic_coverage/community-corrections-escape-capture.json).
