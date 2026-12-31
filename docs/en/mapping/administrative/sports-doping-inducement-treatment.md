## Sports Law Art. 118: liability for organizing, coercing, deceiving, abetting or inducing doping and providing doping substances

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 118: those who organize, coerce, deceive, abet or induce athletes to use doping in sports have illegally held doping substances confiscated by the State Council sports administrative department or provincial-level sports administrative department; directly responsible persons in charge and other directly responsible personnel may not engage in sports management or athlete support work for four years, and for life in serious circumstances. Those who provide or disguisedly provide doping substances to athletes have illegally held doping substances confiscated and are fined 50,000–500,000 yuan; illegal gains are confiscated; and they are barred from sports management and athlete support work for a certain period up to life.

Module `CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment`, namespace `CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 118(1) | Organize/coerce/deceive/abet/induce doping ∧ confiscate illegal doping ∧ four-year bar ∧ lifetime bar in serious cases → Article 118(1) satisfied. | `art118_organizing_doping_liability_iff`, `art118_organizing_doping_liability_negated_iff`, `art118_organizing_doping_liability_edges` |
| Article 118(2) | Provide or disguisedly provide doping ∧ confiscate illegal doping ∧ confiscate illegal gains ∧ bar certain years up to lifetime → Article 118(2) satisfied. | `art118_providing_doping_liability_iff`, `art118_providing_doping_liability_negated_iff`, `art118_providing_doping_liability_edges` |
| Article 118(2) (fine) | Fine of 50,000–500,000 yuan; exact fen band 5,000,000–50,000,000 inclusive. | `art118_providing_penalty_iff` |

**Outside this module.** The assessment of conduct, confiscation, duration of bars, illegal gains and serious circumstances — all determined by external norms or facts.

**Scope note.** Article 118 is verified in two paragraphs: paragraph 1 is a four-way conjunction; paragraph 2 is a four-way conjunction plus exact fine band. Both main models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第118条.md`; national coverage entries are in [`data/semantic_coverage/sports-doping-inducement-treatment.json`](../../../../data/semantic_coverage/sports-doping-inducement-treatment.json).
