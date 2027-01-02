## Community Corrections Law Art. 6: funding guarantee

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 6: governments at each level shall include community correction funds in their own budgets. Funds needed by residents' committees, villagers' committees and other social organizations to assist community correction institutions according to law shall be listed in the institution's own level of government budget as provided.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.Funding`, namespace `CnLaw.Semantics.CommunityCorrections.Funding`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 6 para. 1 (government budget) | Government at each level ∧ includes community correction funds in its budget → para. 1 satisfied. | `art6_budget_inclusion_iff`, `art6_budget_inclusion_negated_iff`, `art6_budget_inclusion_edges` |
| Article 6 para. 2 (assistance funding) | Residents'/villagers' committee or other social organization ∧ assists institution according to law ∧ necessary funds listed in the institution's government budget → para. 2 satisfied. | `art6_assistance_funding_iff`, `art6_assistance_funding_negated_iff`, `art6_assistance_funding_edges` |

**Outside this module.** The assessment of “governments at each level”, “community correction funds”, “own-level government budget”, “assisting according to law” and “as provided” — all determined by external norms or facts.

**Scope note.** Para. 1 of Article 6 is a two-way conjunction; para. 2 is a three-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Funding`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Funding.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第006条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-funding.json`](../../../../data/semantic_coverage/community-corrections-funding.json).
