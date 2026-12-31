## Criminal Law Art. 32: punishments are divided into principal and supplementary punishments

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 32: punishments are divided into principal punishments and supplementary punishments.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PunishmentClassificationCrime` · namespace `CnLaw.Semantics.CriminalPunishmentClassification`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 32 (principal and supplementary punishments) | Is a principal punishment or is a supplementary punishment → Article 32 classification holds. | `art32_classification_iff`, `art32_classification_negated_iff`, `art32_classification_edges` |

**Outside this module.** The assessment of “is a principal punishment” and “is a supplementary punishment” (Articles 33 and 34) — determined by external norms or facts.

**Scope note.** Article 32 uses “or” to characterize the binary classification of principal and supplementary punishments (established if either holds; negated only if both are negated). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PunishmentClassificationCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PunishmentClassificationCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第032条.md`; national coverage entries are in [`data/semantic_coverage/criminal-punishment-classification.json`](../../../../data/semantic_coverage/criminal-punishment-classification.json).
