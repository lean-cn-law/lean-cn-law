## Criminal Law Art. 46: execution of fixed-term imprisonment and life imprisonment, and participation in labor

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 46: offenders sentenced to fixed-term imprisonment or life imprisonment are executed in prisons or other execution premises; those who are able to work shall participate in labor and receive education and reform.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PrisonLaborDutyCrime` · namespace `CnLaw.Semantics.CriminalPrisonLaborDuty`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 46 (labor, education and reform) | Sentenced to fixed-term or life imprisonment ∧ able to work → shall participate in labor and receive education and reform. | `art46_labor_duty_iff`, `art46_labor_duty_negated_iff`, `art46_labor_duty_edges` |

**Outside this module.** The assessment of “sentenced to fixed-term or life imprisonment”, “able to work” and “receive education and reform”; execution arrangements in prisons or other execution premises; specific forms of labor and education — all determined by external norms or facts.

**Scope note.** The requirement of Article 46 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrisonLaborDutyCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrisonLaborDutyCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第046条.md`; national coverage entries are in [`data/semantic_coverage/criminal-prison-labor-duty.json`](../../../../data/semantic_coverage/criminal-prison-labor-duty.json).
