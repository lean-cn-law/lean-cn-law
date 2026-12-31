## Criminal Law Art. 60: repayment of legitimate debts from confiscated property

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 60: where legitimate debts owed by the offender before confiscation of property need to be repaid from the confiscated property, they shall be repaid upon the request of the creditors.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DebtRepaymentConfiscatedPropertyCrime` · namespace `CnLaw.Semantics.CriminalDebtRepaymentConfiscatedProperty`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 60 (repayment from confiscated property) | Legitimate debts owed before confiscation ∧ need to be repaid from confiscated property ∧ creditor requests → shall be repaid from confiscated property. | `art60_debt_repayment_iff`, `art60_debt_repayment_negated_iff`, `art60_debt_repayment_edges` |

**Outside this module.** The assessment of “legitimate debts”, “before confiscation”, “need to be repaid from confiscated property” and “creditor request”; priority of repayment; the Article 59 scope of confiscation — all determined by external norms or facts.

**Scope note.** Article 60 “shall be repaid from confiscated property” is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DebtRepaymentConfiscatedPropertyCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DebtRepaymentConfiscatedPropertyCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第060条.md`; national coverage entries are in [`data/semantic_coverage/criminal-debt-repayment-confiscated-property.json`](../../../../data/semantic_coverage/criminal-debt-repayment-confiscated-property.json).
