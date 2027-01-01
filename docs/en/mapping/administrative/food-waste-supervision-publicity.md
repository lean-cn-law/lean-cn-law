## Anti-Food Waste Law Arts. 17–21, 23: Supervision, Social Co-Governance and Publicity/Education (Thematic Batch)

This thematic batch covers Art. 17 supervision mechanisms and regulatory talks/rectification, Art. 18 organ canteen evaluation/notification, Art. 19 industry association self-discipline/monitoring and consumer associations, Art. 20 spiritual civilisation creation/publicity, Art. 21 school education/management/supervision and Art. 23 food donation matching and encouragement.

Module `CnLaw.Semantics.Administrative.FoodWaste.SupervisionAndPublicity`, namespace `CnLaw.Semantics.FoodWaste.SupervisionAndPublicity`. It does not duplicate existing modules or the Arts. 1–16 batches.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 17 (2 paras.) | Establish supervision/inspection mechanism and urge rectification; talk for serious waste (authorisation) and immediate rectification after talk (conditional norm) → each paragraph holds. | `art17_mechanism_iff`, `art17_talk_iff`, `art17_rectify_iff` |
| Art. 18 | Evaluation/notification system ∧ energy/resource assessment inclusion ∧ economical organ creation inclusion → Art. 18 holds. | `art18_iff`, `art18_negated_iff`, `art18_edges` |
| Art. 19 (3 paras.) | Association self-discipline/group standards/publicity 4 items ∧ monitoring/evaluation/annual disclosure/support/supervision 3 items ∧ consumer association education 2 items → each paragraph holds. | `art19_self_discipline_iff`, `art19_monitoring_iff`, `art19_consumer_iff` |
| Art. 20 (2 paras.) | Units' five spiritual-civilisation/publicity tasks ∧ county-level and above governments' continuous publicity and food security publicity week → each paragraph holds. | `art20_units_iff`, `art20_governments_iff` |
| Art. 21 (3 paras.) | Education authority guidance/urging ∧ school national-condition education/content/activities/habits 4 items ∧ supervision mechanism and reward/punishment measures → each paragraph holds. | `art21_education_iff`, `art21_school_content_iff`, `art21_school_mechanism_iff` |
| Art. 23 (2 paras.) | Donation demand matching/guidance/receipt-distribution 3 items ∧ state encouragement and network platform service 2 items → each paragraph holds. | `art23_donation_iff`, `art23_encouragement_iff` |

**Exclusions.** Art. 22 media duties already have models on main and are not duplicated; Arts. 24–27, 31–32 are left for the next thematic batch. Findings on supervision/talks, evaluation/notification, self-discipline/monitoring, publicity/education and donation are left to external facts or authoritative interpretation; Art. 17 para. 2 includes an authorisation and a conditional norm.

**Usage note.** All 14 models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; Art. 17 para. 2 is modelled as separate talk and rectification conditional norms. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.FoodWaste.SupervisionAndPublicity`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/SupervisionAndPublicity.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_04_074/articles/第017、018、019、020、021、023条.md`; national coverage registration is in [`data/semantic_coverage/food-waste-supervision-publicity.json`](../../../../data/semantic_coverage/food-waste-supervision-publicity.json).
