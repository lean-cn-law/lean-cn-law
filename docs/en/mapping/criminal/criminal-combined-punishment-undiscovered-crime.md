## Criminal Law Art. 70: combined punishment for a newly discovered prior crime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 70: after the judgment is pronounced but before the sentence is completely executed, if the convicted offender is found to have committed another crime before the judgment that has not been sentenced, sentence shall be imposed for the newly discovered crime, and punishment shall be decided for the sentences under the two judgments under Article 69. The term already executed shall be counted within the term decided by the new judgment.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.CombinedPunishmentUndiscoveredCrime` · namespace `CnLaw.Semantics.CriminalCombinedPunishmentUndiscovered`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 70 (elements) | After judgment pronounced ∧ before sentence completed ∧ another crime before judgment is found undisclosed → elements established. | `art70_elements_iff`, `art70_elements_negated_iff`, `art70_elements_edges` |
| Article 70 (credit of executed term) | Already executed ≤ term decided by the new judgment ∧ remaining months + already executed = term decided by the new judgment. | `art70_term_credit_iff`, `art70_term_credit_negated_iff`, `art70_term_credit_edges` |

**Outside this module.** The assessment of “after judgment pronounced”, “before sentence completed” and “newly discovered prior crime”; the caps and upward/downward rules of Article 69 combined punishment — all determined by external norms or facts. The existing defect-ledger lead on the cap inversion between Articles 70 and 71 is not covered or erased by this simple term-credit model; it remains for an Article 69 model.

**Scope note.** The elements of Article 70 are a three-way conjunction; “the term already executed shall be counted within the term decided by the new judgment” is expressed as “already executed ≤ new decision term ∧ remaining + already executed = new decision term” (avoiding truncated subtraction). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CombinedPunishmentUndiscoveredCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentUndiscoveredCrime.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第070条.md`; national coverage entries are in [`data/semantic_coverage/criminal-combined-punishment-undiscovered-crime.json`](../../../../data/semantic_coverage/criminal-combined-punishment-undiscovered-crime.json).
