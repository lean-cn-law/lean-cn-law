## Criminal Law Art. 71: combined punishment for a new crime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 71: after the judgment is pronounced but before the sentence is completely executed, if the convicted offender commits another crime, sentence shall be imposed for the new crime, and punishment shall be decided under Article 69 for the unserved punishment of the former crime and the punishment imposed for the later crime.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.CombinedPunishmentNewCrimeCrime` · namespace `CnLaw.Semantics.CriminalCombinedPunishmentNewCrime`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 71 (elements) | After judgment pronounced ∧ before sentence completed ∧ commits a new crime → elements established. | `art71_elements_iff`, `art71_elements_negated_iff`, `art71_elements_edges` |
| Article 71 (unserved punishment of the former crime) | Already executed ≤ prior sentence ∧ unserved punishment + already executed = prior sentence. | `art71_remaining_term_iff`, `art71_remaining_term_negated_iff`, `art71_remaining_term_edges` |

**Outside this module.** The assessment of “after judgment pronounced”, “before sentence completed” and “commits a new crime”; the caps and upward/downward rules of Article 69 combined punishment — all determined by external norms or facts. The existing defect-ledger lead on the cap inversion between Articles 70 and 71 is not covered or erased by this simple unserved-term model; it remains for an Article 69 model.

**Scope note.** The elements of Article 71 are a three-way conjunction; “the unserved punishment of the former crime” is expressed as “already executed ≤ prior sentence ∧ unserved punishment + already executed = prior sentence” (avoiding truncated subtraction). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CombinedPunishmentNewCrimeCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentNewCrimeCrime.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第071条.md`; national coverage entries are in [`data/semantic_coverage/criminal-combined-punishment-new-crime.json`](../../../../data/semantic_coverage/criminal-combined-punishment-new-crime.json).
