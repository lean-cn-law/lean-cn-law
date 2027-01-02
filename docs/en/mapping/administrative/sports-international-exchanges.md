## Sports Law Art. 14: foreign sports exchanges

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 14: the State encourages foreign sports exchanges, carries forward the Olympic spirit, and supports participation in international sports; foreign sports exchanges adhere to the principles of independence, equality, mutual benefit and mutual respect, safeguard national sovereignty, security, development interests and dignity, and comply with international treaties concluded or acceded to by the PRC.

Module `CnLaw.Semantics.Administrative.Sports.InternationalExchanges`, namespace `CnLaw.Semantics.Administrative.Sports.InternationalExchanges`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 14(1) | Encourage foreign sports exchanges ∧ carry forward Olympic spirit ∧ support participation in international sports → Article 14 satisfied. | `art14_international_exchanges_iff`, `art14_international_exchanges_negated_iff`, `art14_international_exchanges_edges` |
| Article 14(2) (supporting) | Adhere to independence, equality, mutual benefit, mutual respect ∧ safeguard sovereignty, security, development interests and dignity ∧ comply with concluded or acceded international treaties; article and paragraph pinned by theorem. | `art14_international_exchanges_iff`, `art14_supporting_provision` |

**Outside this module.** The assessment of the principles and treaty obligations — all determined by external norms or facts.

**Scope note.** Article 14 is a six-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.InternationalExchanges`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.InternationalExchanges.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第014条.md`; national coverage entries are in [`data/semantic_coverage/sports-international-exchanges.json`](../../../../data/semantic_coverage/sports-international-exchanges.json).
