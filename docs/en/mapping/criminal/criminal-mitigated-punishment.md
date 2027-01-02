## Criminal Law Art. 63: mitigated punishment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 63: where an offender has circumstances for mitigated punishment provided in this Law, punishment shall be imposed below the statutory penalty; where this Law provides several sentencing ranges, punishment shall be imposed within the next lower sentencing range of the statutory range. Although an offender does not have circumstances for mitigated punishment provided in this Law, the offender may, in light of the special circumstances of the case and upon approval by the Supreme People's Court, be sentenced below the statutory penalty.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.MitigatedPunishmentCrime` · namespace `CnLaw.Semantics.CriminalMitigatedPunishment`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 63 para. 1 first sentence (below statutory range) | Has statutory mitigating circumstances ∧ sentenced below the statutory penalty → requirement satisfied. | `art63_paragraph_one_below_range_iff`, `art63_paragraph_one_below_range_negated_iff`, `art63_paragraph_one_below_range_edges` |
| Article 63 para. 1 second sentence (next lower range) | Has statutory mitigating circumstances ∧ several sentencing ranges ∧ sentenced within the next lower range → requirement satisfied. | `art63_paragraph_one_next_range_iff`, `art63_paragraph_one_next_range_negated_iff`, `art63_paragraph_one_next_range_edges` |
| Article 63 para. 2 (special circumstances approved by SPC) | Lacks statutory mitigating circumstances ∧ special circumstances of the case ∧ approved by the Supreme People's Court → may be sentenced below the statutory penalty. | `art63_paragraph_two_approval_iff`, `art63_paragraph_two_approval_negated_iff`, `art63_paragraph_two_approval_edges` |

**Outside this module.** The assessment of “circumstances for mitigated punishment provided in this Law”, “below the statutory penalty”, “next lower sentencing range”, “special circumstances of the case” and “approval by the Supreme People's Court” — all determined by external norms or facts.

**Scope note.** The two sentences of para. 1 are two-way and three-way conjunctions; para. 2 is a three-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MitigatedPunishmentCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MitigatedPunishmentCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第063条.md`; national coverage entries are in [`data/semantic_coverage/criminal-mitigated-punishment.json`](../../../../data/semantic_coverage/criminal-mitigated-punishment.json).
