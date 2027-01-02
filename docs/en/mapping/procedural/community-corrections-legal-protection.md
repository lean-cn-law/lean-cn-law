## Community Corrections Law Art. 15: legal protection for persons engaged in community correction work

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 15: staff of community correction institutions and other persons participating in community correction work who carry out community correction work according to law are protected by law.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.LegalProtection`, namespace `CnLaw.Semantics.CommunityCorrections.LegalProtection`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 15 (scope of protected persons) | Community correction staff ∨ other participants → within protected persons. | `art15_protected_persons_iff`, `art15_protected_persons_negated_iff`, `art15_protected_persons_edges` |
| Article 15 (legal protection) | Within that scope ∧ conducts work according to law → protected by law. | `art15_legal_protection_iff`, `art15_legal_protection_negated_iff`, `art15_legal_protection_edges` |

**Outside this module.** The content of “community correction staff”, “other participants”, “conducting work according to law” and “protected by law” — all determined by external norms or facts.

**Scope note.** The scope of persons under Article 15 is a disjunction; the protection condition is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LegalProtection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LegalProtection.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第015条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-legal-protection.json`](../../../../data/semantic_coverage/community-corrections-legal-protection.json).
