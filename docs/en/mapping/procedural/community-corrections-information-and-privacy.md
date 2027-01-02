## Community Corrections Law Art. 26: understanding, verification, cooperation and privacy protection

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 26: community correction institutions shall understand and master the activities and behavior of subjects. They may verify relevant situations through communication, informatization checks, field visits, etc., and relevant units and individuals shall cooperate. When conducting field visits and other work, institutions shall protect the subject's identity information and personal privacy.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.InformationAndPrivacy`, namespace `CnLaw.Semantics.CommunityCorrections.InformationAndPrivacy`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 26 para. 1 sentence 1 (understanding) | Understands activities ∧ masters behavior → sentence satisfied. | `art26_understanding_iff`, `art26_understanding_negated_iff`, `art26_understanding_edges` |
| Article 26 para. 1 sentence 2 (verification and cooperation) | Verifies by specified means ∧ relevant units/individuals cooperate → sentence satisfied. | `art26_verification_iff`, `art26_verification_negated_iff`, `art26_verification_edges` |
| Article 26 para. 2 (privacy protection) | Conducts field visit etc. ∧ protects identity info and privacy → para. 2 satisfied. | `art26_privacy_protection_iff`, `art26_privacy_protection_negated_iff`, `art26_privacy_protection_edges` |

**Outside this module.** The assessment of “activities and behavior”, “communication, informatization checks, field visits, etc.”, “relevant situations”, “relevant units and individuals”, “identity information and personal privacy” — all determined by external norms or facts.

**Scope note.** The three groups of rules in Article 26 are conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InformationAndPrivacy`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InformationAndPrivacy.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第026条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-information-and-privacy.json`](../../../../data/semantic_coverage/community-corrections-information-and-privacy.json).
