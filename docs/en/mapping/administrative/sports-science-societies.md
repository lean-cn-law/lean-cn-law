## Sports Law Art. 64: sports science social organizations

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 64: sports science social organizations are academic sports social organizations of sports science and technology workers, and shall play a role in developing the sports science and technology cause.

Module `CnLaw.Semantics.Administrative.Sports.SportsScienceSocieties`, namespace `CnLaw.Semantics.Administrative.Sports.SportsScienceSocieties`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 64 (sports science social organizations) | Academic sports social organization ∧ play a role in developing sports science and technology → Article 64 satisfied. | `art64_sports_science_societies_iff`, `art64_sports_science_societies_negated_iff`, `art64_sports_science_societies_edges` |

**Outside this module.** The assessment of academic social organization nature and role — all determined by external norms or facts.

**Scope note.** Article 64 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsScienceSocieties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsScienceSocieties.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第064条.md`; national coverage entries are in [`data/semantic_coverage/sports-science-societies.json`](../../../../data/semantic_coverage/sports-science-societies.json).
