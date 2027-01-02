## Maternal and Infant Health Care Law Arts. 12, 13, 15: Premarital Medical Examination Certificates, Implementation Measures/Fee Relief and Medical Guidance (Thematic Batch)

The [Maternal and Infant Health Care Law of the People's Republic of China](https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992827.html) (`cn_06_011`) was amended for the second time on 2017-11-04 and took effect on 2017-11-05. This thematic batch covers Art. 12 certificate/appraisal at marriage registration, Art. 13 provincial government implementation measures and fee standard/relief (2 paragraphs), and Art. 15 medical institution guidance, 4 models in total.

Module `CnLaw.Semantics.Social.MaternalInfantHealth.PremaritalAndMedicalGuidance`, same namespace. It does not duplicate existing `MaternalInfantHealth.*` modules, the in-flight Arts. 21/24 PR, or this session's Arts. 1–6 PR.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 12 | Marriage registration → holds premarital medical examination certificate ∨ medical appraisal certificate; otherwise not triggered. | `art12_iff`, `art12_negated_iff`, `art12_edges` |
| Art. 13(1) | Provincial-level government → according to local conditions ∧ formulates implementation measures for the premarital medical examination system. | `art13_paragraph1_iff`, `art13_paragraph1_negated_iff`, `art13_paragraph1_edges` |
| Art. 13(2) | Provincial-level government → sets reasonable fee standard ∧ grants reduction/exemption for remote/poverty areas or persons with genuine payment difficulty. | `art13_paragraph2_iff`, `art13_paragraph2_negated_iff`, `art13_paragraph2_edges` |
| Art. 15 | Medical institution ∧ serious disease or exposure to teratogens ∧ pregnancy may endanger life or seriously affect health/fetal development → gives medical guidance. | `art15_iff`, `art15_negated_iff`, `art15_edges` |

**Not included in this batch.** Arts. 34–36, 38, 39 are left for later batches; Arts. 1–6 are handled in an open PR and Arts. 21/24 have an in-flight PR and are not duplicated. Certificate/appraisal types, reasonable fee standards, remote/poverty areas, genuine payment difficulty and medical guidance are left to external facts or authoritative interpretation; nothing here characterises a legislative defect.

**Usage note.** All 4 models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values.

**Validation.** `lake build CnLaw.Semantics.Social.MaternalInfantHealth.PremaritalAndMedicalGuidance`; `python scripts/check_semantics_conformance.py --base origin/main`; `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/MaternalInfantHealth/PremaritalAndMedicalGuidance.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived); `python scripts/check_anti_false_negative.py --files CnLaw/Semantics/Social/MaternalInfantHealth/PremaritalAndMedicalGuidance.lean` (0 blocking). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_06_011/articles/第012、013、015条.md`; national coverage registration is in [`data/semantic_coverage/maternal-health-premarital-guidance.json`](../../../../data/semantic_coverage/maternal-health-premarital-guidance.json).
