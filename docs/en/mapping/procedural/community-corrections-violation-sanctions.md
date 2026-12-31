## Community Corrections Law Art. 59: penalties for violating supervision rules and revocation/re-incarceration handling

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 59: a subject violating supervision and management rules during community correction shall be penalized by the public security organ under the Public Security Administration Punishments Law of the PRC; where circumstances for revoking suspension, parole or temporary execution outside prison exist, it shall be handled according to law.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.ViolationSanctions`, namespace `CnLaw.Semantics.CommunityCorrections.ViolationSanctions`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 59 sentence 1 (public security penalty) | Violates supervision rules during correction ∧ public security organ penalizes under Public Security Administration Punishments Law → sentence satisfied. | `art59_public_security_penalty_iff`, `art59_public_security_penalty_negated_iff`, `art59_public_security_penalty_edges` |
| Article 59 sentence 2 (revocation or re-incarceration) | Has revocation of suspension/parole or temporary execution re-incarceration circumstance ∧ handles according to law → sentence satisfied. | `art59_revocation_or_reincarceration_iff`, `art59_revocation_or_reincarceration_negated_iff`, `art59_revocation_or_reincarceration_edges` |

**Outside this module.** The assessment of “violation of supervision rules”, “Public Security Administration Punishments Law”, “revocation or re-incarceration circumstances” and “handling according to law” — all determined by external norms or facts.

**Scope note.** Both sentences of Article 59 are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ViolationSanctions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ViolationSanctions.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第059条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-violation-sanctions.json`](../../../../data/semantic_coverage/community-corrections-violation-sanctions.json).
