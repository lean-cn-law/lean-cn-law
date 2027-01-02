## Criminal Law Art. 420: definition of crimes of servicemen's transgression of duties

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 420: an act of a serviceman who transgresses his duties, endangers the State's military interests, and is punishable by criminal penalty according to law is a crime of servicemen's transgression of duties.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryDutyViolationDefinitionCrime` · namespace `CnLaw.Semantics.CriminalMilitaryDutyViolation`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 420 (definition) | Serviceman transgresses duties ∧ endangers the State's military interests ∧ punishable by law → crime of servicemen's transgression of duties. | `art420_definition_iff`, `art420_definition_negated_iff`, `art420_definition_edges` |

**Outside this module.** The assessment of “serviceman”, “transgresses duties”, “endangers the State's military interests” and “punishable by criminal penalty according to law”; the elements of the specific crimes in this Chapter (Articles 421 to 451) — all determined by external norms or facts.

**Scope note.** The definition in Article 420 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryDutyViolationDefinitionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryDutyViolationDefinitionCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第420条.md`; national coverage entries are in [`data/semantic_coverage/criminal-military-duty-violation-definition.json`](../../../../data/semantic_coverage/criminal-military-duty-violation-definition.json).
