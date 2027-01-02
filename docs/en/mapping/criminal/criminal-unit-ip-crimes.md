## Criminal Law Art. 220: unit crimes under this section (IP crimes)

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 220: where a unit commits a crime provided in Articles 213 to 219-1 of this section, the unit shall be fined, and the directly responsible persons in charge and other directly responsible personnel shall be punished in accordance with the respective articles of this section.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.UnitIpCrimesCrime` · namespace `CnLaw.Semantics.CriminalUnitIpCrimes`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 220 (unit crimes under this section) | Unit ∧ commits a crime in Articles 213 to 219-1 of this section → unit fined and directly responsible personnel punished per respective articles. | `art220_unit_crimes_iff`, `art220_unit_crimes_negated_iff`, `art220_unit_crimes_edges` |

**Outside this module.** The assessment of “unit”, “crimes provided in Articles 213 to 219-1 of this section” and “directly responsible persons in charge and other directly responsible personnel”; the elements and penalties of the respective articles — all determined by external norms or facts.

**Scope note.** The requirement of Article 220 is a two-way conjunction (the listed articles are aggregated into one element). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitIpCrimesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitIpCrimesCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第220条.md`; national coverage entries are in [`data/semantic_coverage/criminal-unit-ip-crimes.json`](../../../../data/semantic_coverage/criminal-unit-ip-crimes.json).
