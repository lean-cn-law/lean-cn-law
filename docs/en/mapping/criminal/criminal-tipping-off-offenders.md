## Criminal Law Art. 362: tipping off offenders

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 362: personnel of hotels, catering services, cultural and entertainment businesses, taxi services and similar units who, when public security organs investigate prostitution or whoring, tip off offenders, in serious circumstances: convicted and punished under Article 310.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.TippingOffOffendersCrime` · namespace `CnLaw.Semantics.CriminalTippingOffOffenders`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 362 (tipping off offenders) | Personnel of listed units ∧ during public security investigation of prostitution/whoring ∧ tips off offenders ∧ serious circumstances → convicted and punished under Article 310. | `art362_elements_iff`, `art362_elements_negated_iff`, `art362_elements_edges` |

**Outside this module.** The assessment of “personnel of hotels, catering, entertainment, taxi and similar units”, “during public security investigation of prostitution or whoring”, “tipping off” and “serious circumstances”; the elements and penalties of Article 310 — all determined by external norms or facts.

**Scope note.** The elements of Article 362 are a four-way conjunction, referring to Article 310 (harbouring or shielding). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TippingOffOffendersCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TippingOffOffendersCrime.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第362条.md`; national coverage entries are in [`data/semantic_coverage/criminal-tipping-off-offenders.json`](../../../../data/semantic_coverage/criminal-tipping-off-offenders.json).
