## Degree Law Arts. 1–9: General Provisions and Degree Work System (Chapter 1 Batch)

Chapter 1 (Arts. 1–9) of the PRC Degree Law (`cn_04_079`, adopted 2024-04-26, effective 2025-01-01): legislative purposes and basis, degree system and types, guiding ideology, application eligibility, degree-granting units and points, State Council Academic Degrees Committee and expert groups, State Council education department, provincial degree committees and education departments, and degree evaluation committee duties and subcommittee delegation.

Module `CnLaw.Semantics.Administrative.Degree.GeneralProvisions`, namespace `CnLaw.Semantics.Administrative.Degree.GeneralProvisions`. It does not duplicate existing `Degree.Authorization`, `GrantingProcedure` etc.; this chapter-batch PR covers Arts. 1–9 with 14 models.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 | All seven legislative purposes and constitutional basis → Art. 1 holds. | `art1_iff`, `art1_negated_iff`, `art1_edges` |
| Art. 2 | Degree system ∧ bachelor/master/doctor ∧ academic/professional types ∧ awarded by discipline/professional categories → Art. 2 holds. | `art2_iff`, `art2_negated_iff`, `art2_edges` |
| Art. 3 | All six guiding-ideology requirements → Art. 3 holds. | `art3_iff`, `art3_negated_iff`, `art3_edges` |
| Art. 4 | CPC leadership and socialist system, Chinese citizen, study/other state-prescribed education, meeting academic/professional level → may apply (conditional norm); failed precondition not triggered. | `art4_iff`, `art4_negated_iff`, `art4_edges` |
| Art. 5 | Approved institutions are granting units ∧ disciplines/majors are granting points ∧ may confer degrees under this Law → Art. 5 holds. | `art5_iff`, `art5_negated_iff`, `art5_edges` |
| Art. 6 (3 paras.) | State Council establishes committee and leads work; composition/removal and 5-year term (exact Nat); expert group reviews/evaluates/supervises/advises → each paragraph holds. | `art6_paragraph1_iff`, `art6_paragraph2_iff`, `art6_paragraph3_iff` |
| Art. 7 (2 paras.) | Committee sets office in State Council education department and office handles daily work; education department responsible for national degree management → each paragraph holds. | `art7_paragraph1_iff`, `art7_paragraph2_iff` |
| Art. 8 (2 paras.) | Provincial governments establish provincial committee under State Council committee guidance leading regional work; provincial education department responsible regionally → each paragraph holds. | `art8_paragraph1_iff`, `art8_paragraph2_iff` |
| Art. 9 (2 paras.) | Granting units establish evaluation committee with six duties (seven-item conjunction); may establish subcommittees and delegate (authorisation) → each paragraph holds. | `art9_paragraph1_iff`, `art9_paragraph2_iff` |

**Not included.** Art. 10 onward left for subsequent chapter/thematic batches; specific findings on eligibility, conferral qualifications, committee duties and approvals are left to external facts or authoritative interpretation; Art. 6 para. 2 "five-year term" uses exact Nat threshold 5 (4/5/6 boundary checks).

**Usage note.** All 14 models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; Art. 4 uses `condition.not.or consequence`. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.Degree.GeneralProvisions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Degree/GeneralProvisions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_04_079/articles/第001条.md` through `第009条.md`; national coverage registration is in [`data/semantic_coverage/degree-general-provisions.json`](../../../../data/semantic_coverage/degree-general-provisions.json).
