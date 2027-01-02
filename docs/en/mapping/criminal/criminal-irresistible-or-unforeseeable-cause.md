## Criminal Law Art. 16: irresistible force and unforeseeable accident

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 16: although an act objectively causes a harmful result, if it is not due to intent or negligence but is caused by an irresistible or unforeseeable cause, it is not a crime.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.IrresistibleOrUnforeseeableCauseCrime` · namespace `CnLaw.Semantics.CriminalIrresistibleOrUnforeseeableCause`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 16 (irresistible or unforeseeable cause) | Act objectively caused harmful result ∧ not due to intent or negligence ∧ caused by irresistible or unforeseeable cause → not a crime. | `art16_no_crime_iff`, `art16_no_crime_negated_iff`, `art16_no_crime_edges` |

**Outside this module.** The assessment of “irresistible”, “unforeseeable” and “intent or negligence”; the elements of Articles 14 and 15 — all determined by external norms or facts.

**Scope note.** The non-crime requirement of Article 16 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IrresistibleOrUnforeseeableCauseCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.IrresistibleOrUnforeseeableCauseCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第016条.md`; national coverage entries are in [`data/semantic_coverage/criminal-irresistible-or-unforeseeable-cause.json`](../../../../data/semantic_coverage/criminal-irresistible-or-unforeseeable-cause.json).
