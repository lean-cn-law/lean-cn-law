## Criminal Law Art. 59: scope and prohibitions of confiscation of property

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 59: confiscation of property means the confiscation of part or all of the property owned by the offender personally. Where all property is confiscated, necessary living expenses shall be retained for the offender and his dependent family members. When confiscation of property is imposed, property owned by or due to family members of the offender shall not be confiscated.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ConfiscationPropertyScopeCrime` · namespace `CnLaw.Semantics.CriminalConfiscationPropertyScope`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 59 para. 1 first sentence (scope) | Confiscates part ∨ confiscates all of the offender's personal property → within the scope of confiscation. | `art59_confiscation_scope_iff`, `art59_confiscation_scope_negated_iff`, `art59_confiscation_scope_edges` |
| Article 59 para. 1 second sentence (living expenses) | Confiscates all property ∧ fails to retain necessary living expenses for the offender and dependent family → violates the retention duty. | `art59_retention_violation_iff`, `art59_retention_violation_negated_iff`, `art59_retention_violation_edges` |
| Article 59 para. 2 (family property) | When imposing confiscation ∧ confiscates property owned by or due to family members → violates the prohibition. | `art59_family_property_violation_iff`, `art59_family_property_violation_negated_iff`, `art59_family_property_violation_edges` |

**Outside this module.** The assessment of “personal property”, “part or all”, “necessary living expenses”, “dependent family members” and “property owned by or due to family members”; Article 60 repayment of legitimate debts from confiscated property; execution procedures; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** Paragraph 1 first sentence scope is a two-way alternative (or); the retention-duty violation and the para. 2 prohibition violation are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ConfiscationPropertyScopeCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ConfiscationPropertyScopeCrime.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第059条.md`; national coverage entries are in [`data/semantic_coverage/criminal-confiscation-property-scope.json`](../../../../data/semantic_coverage/criminal-confiscation-property-scope.json).
