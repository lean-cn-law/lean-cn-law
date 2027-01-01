## Degree Law Arts. 36, 38, 42–45: Informationization, Certificate Invalidity, Military Degrees, Honorary Doctorates, Overseas Degrees and Commencement (Thematic Batch)

This batch covers Art. 36 degree information management, Art. 38 invalid certificates and handling under the Education Law, Art. 42 military degree committee, Art. 43 honorary doctorates (3 paragraphs), Art. 44 overseas individuals/institutions (4 paragraphs), and Art. 45 commencement and simultaneous repeal of the Degree Regulations (two models). After this batch all 45 articles of the Degree Law have open PR coverage.

Module `CnLaw.Semantics.Administrative.Degree.TailProvisions`, same namespace. It does not duplicate existing `Degree.*` modules or the previous two batches.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 36 | Strengthen informationization ∧ improve degree information system ∧ provide information services to society according to law → Art. 36 holds. | `art36_iff`, `art36_negated_iff`, `art36_edges` |
| Art. 38 | Where degree granted/certificate issued in violation, education authority declares certificate invalid ∧ handles under Education Law; no violation not triggered. | `art38_iff`, `art38_negated_iff`, `art38_edges` |
| Art. 42 | Military establishes degree committee ∧ manages military academies/research institutions under this Law → Art. 42 holds. | `art42_iff`, `art42_negated_iff`, `art42_edges` |
| Art. 43 para. 1 | Outstanding contributions in academic/specialized fields or science-education/cultural exchange, or major contributions to world peace/human development → may award honorary doctorate (conditional norm, disjunctive premise). | `art43_paragraph1_iff`, `art43_paragraph1_negated_iff`, `art43_paragraph1_edges` |
| Art. 43 para. 2 | Doctoral-granting unit ∧ evaluation committee approval ∧ State Council committee approval → may award honorary doctorate; failed precondition not triggered. | `art43_paragraph2_iff`, `art43_paragraph2_negated_iff`, `art43_paragraph2_edges` |
| Art. 43 para. 3 | Award measures ∧ revocation measures both formulated by State Council degree committee → para. 3 holds. | `art43_paragraph3_iff`, `art43_paragraph3_negated_iff`, `art43_paragraph3_edges` |
| Art. 44 (4 paras.) | Overseas individual application meeting conditions/procedures; overseas conferral applies this Law; overseas institution conferring in China complies with Chinese laws; recognition strictly per State provisions. | `art44_paragraph1_iff` and three companion groups |
| Art. 45 (two models) | Valid Gregorian date ≥ 2025-01-01 in force (exact Ymd); Law's effectiveness repeals Degree Regulations simultaneously (conditional norm). | `art45_commencement_iff`, `art45_repeal_iff` etc. |

**Not included in this batch.** Specific findings on informationization, invalid certificate handling, military degree management, honorary doctorates and overseas degree recognition are left to external facts or authoritative interpretation; Art. 45 publication date 2024-04-26, commencement 2025-01-01, invalid dates fail closed.

**Usage note.** All 12 models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; Arts. 38, 43 paras. 1–2, 44 paras. 1–3 and Art. 45 repeal use `condition.not.or consequence`. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.Degree.TailProvisions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Degree/TailProvisions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_04_079/articles/第036、038、042、043、044、045条.md`; national coverage registration is in [`data/semantic_coverage/degree-tail-provisions.json`](../../../../data/semantic_coverage/degree-tail-provisions.json).
