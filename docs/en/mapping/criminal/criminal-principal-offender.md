## Criminal Law Art. 26: principal offender and criminal group

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 26: a person who organizes or leads a criminal group in criminal activities, or plays a major role in a joint crime, is a principal offender. A criminal group is a relatively stable criminal organization formed by three or more persons for the purpose of jointly committing crimes. A ringleader who organizes or leads a criminal group is punished according to all crimes committed by the group. A principal offender other than those in the third paragraph is punished according to all crimes he participated in or organized or directed.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalOffenderCrime` · namespace `CnLaw.Semantics.CriminalPrincipalOffender`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 26 para. 1 (principal offender) | Organizes or leads a criminal group ∨ plays a major role in a joint crime → principal offender established. | `art26_principal_iff`, `art26_principal_negated_iff`, `art26_principal_edges` |
| Article 26 para. 2 (criminal group) | Three or more members ∧ formed to commit crimes jointly ∧ relatively stable criminal organization → criminal group established. | `art26_criminal_group_iff`, `art26_criminal_group_negated_iff`, `art26_criminal_group_edges` |
| Article 26 paras. 3–4 (punishment scope) | Ringleader of the criminal group → punished according to all crimes committed by the group; principal offenders other than para. 3 → punished according to all crimes participated in or organized or directed; the tiers are exclusive. | `art26_punishment_scope_tiers_iff`, `art26_punishment_scope_tiers_negated_iff`, `art26_punishment_scope_tiers_exclusive`, `art26_punishment_scope_tiers_edges` |

**Outside this module.** The assessment of “organizing or leading a criminal group”, “playing a major role in a joint crime”, “relatively stable criminal organization” and “all crimes”; Articles 27–29 (accessory, coerced accomplice, instigator); combined punishment and sentencing discretion — all determined by external norms or facts.

**Scope note.** Paragraph 1 principal offender is a two-way alternative (or); paragraph 2 criminal group is a three-way conjunction (member count numericized as ≥3); paras. 3–4 punishment scope has two exclusive tiers. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalOffenderCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrincipalOffenderCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第026条.md`; national coverage entries are in [`data/semantic_coverage/criminal-principal-offender.json`](../../../../data/semantic_coverage/criminal-principal-offender.json).
