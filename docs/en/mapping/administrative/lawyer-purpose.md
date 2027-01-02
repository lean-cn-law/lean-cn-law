## Law of Lawyers Art. 1: legislative purpose

The Law of Lawyers of the PRC (`cn_04_027`, fourth amendment 2026-08-28, effective 2026-09-01), Article 1: this Law is enacted in accordance with the Constitution to improve the lawyer system, regulate lawyers' practice conduct, safeguard lawyers' lawful practice, and give play to lawyers' role in the construction of socialist rule of law.

Module `CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose`, namespace `CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose`. Distinct from the existing `LawyersAndNotarization` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1 (legislative purpose) | Improve lawyer system ∧ regulate practice conduct ∧ safeguard lawful practice ∧ give play to role in socialist rule of law ∧ per Constitution → Article 1 purpose satisfied. | `art1_lawyer_purpose_iff`, `art1_lawyer_purpose_negated_iff`, `art1_lawyer_purpose_edges` |

**Outside this module.** The assessment of the five purposes — all determined by external norms or facts.

**Scope note.** Article 1 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose.lean --check-downstream` (17 candidates: 17 valid, 0 invalid; killed 17/17, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_027/articles/第001条.md`; national coverage entries are in [`data/semantic_coverage/lawyer-purpose.json`](../../../../data/semantic_coverage/lawyer-purpose.json).
