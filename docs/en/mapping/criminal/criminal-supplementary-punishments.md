## Criminal Law Art. 34: types of supplementary punishments

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 34: supplementary punishments are: (1) fines; (2) deprivation of political rights; (3) confiscation of property. Supplementary punishments may also be applied independently.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryPunishmentsCrime` · namespace `CnLaw.Semantics.CriminalSupplementaryPunishments`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 34 (types of supplementary punishments) | Belongs to fine, deprivation of political rights or confiscation of property → supplementary punishment. | `art34_supplementary_punishments_iff`, `art34_supplementary_punishments_negated_iff`, `art34_supplementary_punishments_edges` |

**Outside this module.** The assessment of “fines”, “deprivation of political rights” and “confiscation of property”; the rule that supplementary punishments may be applied independently; Article 35 deportation of foreign offenders; conditions and ranges of each supplementary punishment — all determined by external norms or facts.

**Scope note.** Article 34 supplementary punishments are a three-way alternative (or). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryPunishmentsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SupplementaryPunishmentsCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第034条.md`; national coverage entries are in [`data/semantic_coverage/criminal-supplementary-punishments.json`](../../../../data/semantic_coverage/criminal-supplementary-punishments.json).
