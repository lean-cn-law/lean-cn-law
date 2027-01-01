## Criminal Law Art. 4: equality in the application of law

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 4: the law applies equally to any person who commits a crime. No one is allowed to have privileges beyond the law.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.EqualityBeforeLawCrime` · namespace `CnLaw.Semantics.CriminalEqualityBeforeLaw`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 4 para. 1 (equal application of law) | Any person commits a crime → equal application of law applies (no distinction based on status). | `art4_equal_application_iff`, `art4_equal_application_negated_iff`, `art4_equal_application_edges` |
| Article 4 para. 2 (no privilege beyond law) | No privilege beyond law (negation of “has privilege beyond law”) → para. 2 requirement satisfied; holding such privilege violates the paragraph. | `art4_no_privilege_beyond_law_iff`, `art4_no_privilege_beyond_law_negated_iff`, `art4_no_privilege_beyond_law_edges` |

**Outside this module.** The assessment of “any person commits a crime”, “equal application of law” and “privilege beyond law”; Articles 3, 5 and the elements of specific offences — all determined by external norms or facts.

**Scope note.** Para. 1 is a single-condition applicability rule; para. 2 is modeled as the negation of “has privilege beyond law”. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EqualityBeforeLawCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.EqualityBeforeLawCrime.lean --check-downstream` (4 candidates: 4 valid, 0 invalid; killed 4/4, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第004条.md`; national coverage entries are in [`data/semantic_coverage/criminal-equality-before-law.json`](../../../../data/semantic_coverage/criminal-equality-before-law.json).
