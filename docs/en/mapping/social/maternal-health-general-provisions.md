## Maternal and Infant Health Care Law Arts. 1–6: General Provisions (Chapter Batch)

The [Maternal and Infant Health Care Law of the People's Republic of China](https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992827.html) (`cn_06_011`) was amended for the second time on 2017-11-04 and took effect on 2017-11-05. This chapter batch covers Chapter 1 General Provisions Arts. 1–6 (Arts. 2, 3 and 4 each have two paragraphs), 9 models in total.

Module `CnLaw.Semantics.Social.MaternalInfantHealth.GeneralProvisions`, same namespace. It does not duplicate existing `MaternalInfantHealth.CareServices`, `MedicalAdvice`, `Appraisal`, `RegionalResponsibilities`, `Practice` or the in-flight Arts. 21/24 PR.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 | Safeguard mothers' and infants' health ∧ improve birth population quality ∧ according to the Constitution → legislative purposes hold. | `art1_iff`, `art1_negated_iff`, `art1_edges` |
| Art. 2(1) | Develop maternal/infant health undertakings ∧ provide necessary conditions and material assistance ∧ enable mothers/infants to obtain health care services → requirement holds. | `art2_paragraph1_iff`, `art2_paragraph1_negated_iff`, `art2_paragraph1_edges` |
| Art. 2(2) | Remote or poverty-stricken area → state gives support; otherwise not triggered. | `art2_paragraph2_iff`, `art2_paragraph2_negated_iff`, `art2_paragraph2_edges` |
| Art. 3(1) | People's governments at all levels → lead maternal and infant health work. | `art3_paragraph1_iff`, `art3_paragraph1_negated_iff`, `art3_paragraph1_edges` |
| Art. 3(2) | Maternal and infant health undertaking → included in national economic and social development plan. | `art3_paragraph2_iff`, `art3_paragraph2_negated_iff`, `art3_paragraph2_edges` |
| Art. 4(1) | State Council health administrative department → administer national work ∧ propose graded/classified guidance principles ∧ supervise/regulate. | `art4_paragraph1_iff`, `art4_paragraph1_negated_iff`, `art4_paragraph1_edges` |
| Art. 4(2) | Other relevant State Council departments ∧ within their duties → cooperate with health department. | `art4_paragraph2_iff`, `art4_paragraph2_negated_iff`, `art4_paragraph2_edges` |
| Art. 5 | Encourage/support education/research ∧ promote advanced/practical technologies ∧ popularize scientific knowledge → requirement holds. | `art5_iff`, `art5_negated_iff`, `art5_edges` |
| Art. 6 | Outstanding performance in work ∨ significant achievement in research → reward; neither ground means not triggered. | `art6_iff`, `art6_negated_iff`, `art6_edges` |

**Not included in this batch.** Among Arts. 7–39, remaining uncovered Arts. 12, 13, 15, 34–36, 38, 39 are left for later batches; Arts. 21 and 24 have an in-flight thematic PR and are not duplicated; other articles are covered by existing modules. "Remote or poverty-stricken area" in Art. 2(2), "graded and classified guidance principles" in Art. 4, and "outstanding performance/significant achievement" in Art. 6 are left to external facts or authoritative interpretation; nothing here characterises a legislative defect.

**Usage note.** All 9 models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values.

**Validation.** `lake build CnLaw.Semantics.Social.MaternalInfantHealth.GeneralProvisions`; `python scripts/check_semantics_conformance.py --base origin/main`; `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/MaternalInfantHealth/GeneralProvisions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived); `python scripts/check_anti_false_negative.py --files CnLaw/Semantics/Social/MaternalInfantHealth/GeneralProvisions.lean` (0 blocking). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_06_011/articles/第001至006条.md`; national coverage registration is in [`data/semantic_coverage/maternal-health-general-provisions.json`](../../../../data/semantic_coverage/maternal-health-general-provisions.json).
