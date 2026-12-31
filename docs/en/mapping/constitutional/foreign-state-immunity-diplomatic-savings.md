## Foreign State Immunity Law Art. 20: preservation of diplomatic missions' and foreign officials' privileges and immunities

The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01), Article 20: this Law does not affect the privileges and immunities enjoyed by foreign diplomatic missions, consular posts, special missions, permanent missions to international organizations, delegations to international conferences and relevant personnel under PRC law and international treaties concluded or participated in by the PRC; nor does it affect privileges and immunities enjoyed by foreign heads of state, heads of government, foreign ministers and other officials of equivalent status under PRC law, international treaties concluded or participated in by the PRC, and customary international law.

Module `CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings`, namespace `CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings`. Distinct from the existing `Immunity` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 20(1) | Diplomatic missions and personnel ∧ privileges/immunities under PRC law and treaties unaffected → Article 20(1) satisfied. | `art20_diplomatic_institutions_savings_iff`, `art20_diplomatic_institutions_savings_negated_iff`, `art20_diplomatic_institutions_savings_edges` |
| Article 20(2) | Foreign heads of state etc. ∧ privileges/immunities under law, treaties and custom unaffected → Article 20(2) satisfied. | `art20_state_official_savings_iff`, `art20_state_official_savings_negated_iff`, `art20_state_official_savings_edges` |

**Outside this module.** The assessment of institution/personnel scope, bases for privileges and immunities, and non-affection by this Law — all determined by external norms or facts.

**Scope note.** Article 20 is verified in two paragraphs, each a two-way conjunction. Both models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_052/articles/第020条.md`; national coverage entries are in [`data/semantic_coverage/foreign-state-immunity-diplomatic-savings.json`](../../../../data/semantic_coverage/foreign-state-immunity-diplomatic-savings.json).
