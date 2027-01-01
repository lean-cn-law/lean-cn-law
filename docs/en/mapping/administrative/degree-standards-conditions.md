## Degree Law Arts. 11, 17, 18, 22: Degree Conferral Standards, Conditions and Evaluation (Thematic Batch)

This thematic batch covers Art. 11 determination/publication of evaluation committee and subcommittee matters, Art. 17 discipline and degree-point layout and special rulemaking power (2 paragraphs), Art. 18 applicant basics and conferral conditions (2 paragraphs), and Art. 22 formulation/publication of specific conferral standards.

Module `CnLaw.Semantics.Administrative.Degree.StandardsAndConditions`, namespace `CnLaw.Semantics.Administrative.Degree.StandardsAndConditions`. It does not duplicate existing `Degree.*` modules or the Chapter 1 batch.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 11 | Composition, term, division of responsibilities and working procedures all determined and published by granting unit → Art. 11 holds. | `art11_iff`, `art11_negated_iff`, `art11_edges` |
| Art. 17 para. 1 | Optimise layout ∧ strengthen basic/emerging/interdisciplinary disciplines → para. 1 holds. | `art17_paragraph1_iff`, `art17_paragraph1_negated_iff`, `art17_paragraph1_edges` |
| Art. 17 para. 2 | Based on major national etc. needs ∧ may separately prescribe setting/layout/conferral conditions/procedures → para. 2 holds (authorisation). | `art17_paragraph2_iff`, `art17_paragraph2_negated_iff`, `art17_paragraph2_edges` |
| Art. 18 para. 1 | CPC leadership ∧ socialist system ∧ Constitution/laws/academic ethics/norms → para. 1 holds. | `art18_paragraph1_iff`, `art18_paragraph1_negated_iff`, `art18_paragraph1_edges` |
| Art. 18 para. 2 | Study/other state-prescribed education ∧ meets academic/professional level → unit grants degree under Arts. 19–21 conditions; failed condition not triggered. | `art18_paragraph2_iff`, `art18_paragraph2_negated_iff`, `art18_paragraph2_edges` |
| Art. 22 | Formulate specific standards ∧ based on Arts. 18–21 and own evaluation standards ∧ scientific orientation/listening ∧ publication → Art. 22 holds. | `art22_iff`, `art22_negated_iff`, `art22_edges` |

**Not included in this batch.** Art. 17 para. 2 "major national needs and economic development, technological innovation, cultural inheritance, people's life and health needs", Art. 18 para. 2 conditions in Arts. 19–21 and Art. 22 academic evaluation standards are left to external facts/authoritative interpretation and corresponding modules; Arts. 12–16, 19–21 already covered on main are not duplicated.

**Usage note.** All six models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; Art. 18 para. 2 uses the conditional norm `condition.not.or consequence`. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.Degree.StandardsAndConditions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Degree/StandardsAndConditions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_04_079/articles/第011、017、018、022条.md`; national coverage registration is in [`data/semantic_coverage/degree-standards-conditions.json`](../../../../data/semantic_coverage/degree-standards-conditions.json).
