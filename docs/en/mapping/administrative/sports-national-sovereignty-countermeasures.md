## Sports Law Art. 120: countermeasures against harm to national sovereignty and related interests

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 120: where any country, region or organization harms the sovereignty, security, development interests or dignity of the PRC in international sports, the PRC may take corresponding measures in light of actual circumstances.

Module `CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures`, namespace `CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 120 (countermeasures) | Foreign country/region/organization harms PRC sovereignty/security/development interests/dignity in international sports ∧ PRC takes corresponding measures based on actual circumstances → Article 120 satisfied. | `art120_national_sovereignty_countermeasures_iff`, `art120_national_sovereignty_countermeasures_negated_iff`, `art120_national_sovereignty_countermeasures_edges` |

**Outside this module.** The assessment of harm and choice of measures — all determined by external norms or facts; “may” is modelled as a discretionary action input.

**Scope note.** Article 120 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第120条.md`; national coverage entries are in [`data/semantic_coverage/sports-national-sovereignty-countermeasures.json`](../../../../data/semantic_coverage/sports-national-sovereignty-countermeasures.json).
