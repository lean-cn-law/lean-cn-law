## Sports Law Art. 55: State Council sports administrative department formulates anti-doping norms

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 55: the State Council sports administrative department is responsible for formulating anti-doping norms.

Module `CnLaw.Semantics.Administrative.Sports.AntiDopingNorms`, namespace `CnLaw.Semantics.Administrative.Sports.AntiDopingNorms`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 55 (anti-doping norms) | State Council sports department ∧ responsible for formulating anti-doping norms → Article 55 satisfied. | `art55_anti_doping_norms_iff`, `art55_anti_doping_norms_negated_iff`, `art55_anti_doping_norms_edges` |

**Outside this module.** The content of anti-doping norms is determined by external norms or facts.

**Scope note.** Article 55 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingNorms`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingNorms.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第055条.md`; national coverage entries are in [`data/semantic_coverage/sports-anti-doping-norms.json`](../../../../data/semantic_coverage/sports-anti-doping-norms.json).
