## Sports Law Art. 53: anti-doping prohibitions in sports

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 53: the State advocates healthy, civilized and fair-competition sports and prohibits the use of doping in sports; no organization or individual may organize, coerce, deceive, instigate or induce sports participants to use doping, nor provide or disguisedly provide doping to sports participants.

Module `CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition`, namespace `CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 53(1) | Advocate healthy, civilized, fair sports ∧ no use of doping → Article 53 satisfied. | `art53_anti_doping_prohibition_iff`, `art53_anti_doping_prohibition_negated_iff`, `art53_anti_doping_prohibition_edges` |
| Article 53(2) (supporting) | No organizing/coercing/deceiving/instigating/inducing doping use ∧ no providing or disguisedly providing doping; article and paragraph pinned by theorem. | `art53_anti_doping_prohibition_iff`, `art53_supporting_provision` |

**Outside this module.** The assessment of doping and prohibited conduct — all determined by external norms or facts; prohibited conduct is modelled as facts of non-occurrence.

**Scope note.** Article 53 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第053条.md`; national coverage entries are in [`data/semantic_coverage/sports-anti-doping-prohibition.json`](../../../../data/semantic_coverage/sports-anti-doping-prohibition.json).
