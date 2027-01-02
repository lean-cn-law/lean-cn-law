## Criminal Law Art. 33: types of principal punishments

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 33: principal punishments are: (1) public surveillance; (2) criminal detention; (3) fixed-term imprisonment; (4) life imprisonment; (5) the death penalty.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalPunishmentsCrime` · namespace `CnLaw.Semantics.CriminalPrincipalPunishments`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 33 (types of principal punishments) | Belongs to public surveillance, criminal detention, fixed-term imprisonment, life imprisonment or the death penalty → principal punishment. | `art33_principal_punishments_iff`, `art33_principal_punishments_negated_iff`, `art33_principal_punishments_edges` |

**Outside this module.** The assessment of “public surveillance”, “criminal detention”, “fixed-term imprisonment”, “life imprisonment” and “the death penalty”; terms, execution and application conditions of each principal punishment — all determined by external norms or facts.

**Scope note.** Article 33 principal punishments are a five-way alternative (or). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalPunishmentsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrincipalPunishmentsCrime.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第033条.md`; national coverage entries are in [`data/semantic_coverage/criminal-principal-punishments.json`](../../../../data/semantic_coverage/criminal-principal-punishments.json).
