## Firearms Control Law Arts. 1, 2, 3, 5: General Provisions and Official Firearms Allocation (Chapter 1 Batch)

Chapter 1 Arts. 1, 2, 3, 5 of the PRC Firearms Control Law (`cn_04_030`, amended and effective 2015-04-24): legislative purposes, scope of application (including special rules for PLA/armed police/militia firearms), strict control and prohibited acts, reporting/protection/reward, and official firearms allocation and measure-making.

Module `CnLaw.Semantics.Administrative.FirearmsControl.GeneralProvisions`, same namespace. It does not duplicate existing `FirearmsControl.Permits`, `ManufactureCustody`, `EntryExit`, `Oversight` or `Penalties` modules; Arts. 4, 6–15, 19, 20, 23 etc. already covered on main are not repeated.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 | Strengthen firearms control ∧ maintain public order ∧ safeguard public safety → Art. 1 holds. | `art1_iff`, `art1_negated_iff`, `art1_edges` |
| Art. 2 para. 1 | Within PRC territory ∧ firearms management applies this Law → para. 1 holds. | `art2_paragraph1_iff`, `art2_paragraph1_negated_iff`, `art2_paragraph1_edges` |
| Art. 2 para. 2 | State Council/CMC separate provisions ∧ special provisions apply to PLA/armed police/militia firearms → para. 2 holds. | `art2_paragraph2_iff`, `art2_paragraph2_negated_iff`, `art2_paragraph2_edges` |
| Art. 3 para. 1 | Strict control ∧ prohibit unlawful holding/manufacture/trade/transport/lease/lending → para. 1 holds. | `art3_paragraph1_iff`, `art3_paragraph1_negated_iff`, `art3_paragraph1_edges` |
| Art. 3 para. 2 | Severe punishment ∧ duty to report ∧ protect informants/reward meritorious persons → para. 2 holds. | `art3_paragraph2_iff`, `art3_paragraph2_negated_iff`, `art3_paragraph2_edges` |
| Art. 5 paras. 1–3 | Listed law enforcement/judicial personnel and dedicated guards/escorts of important units may be equipped with official firearms where necessary (conditional norms, two paragraphs); specific measures by State Council public security dept with relevant organs under strict control principle and State Council approval → each paragraph holds. | `art5_paragraph1_iff`, `art5_paragraph2_iff`, `art5_paragraph3_iff` etc. |

**Not included in this batch.** Arts. 16–18, 21, 22, 24, 39–42, 45–50 left for subsequent chapter/thematic batches; specific findings on firearms management, violations, reporting and necessity are left to external facts or authoritative interpretation; "may" in Art. 5 paras. 1–2 is permissive.

**Usage note.** All eight models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; Art. 5 paras. 1–2 use `condition.not.or consequence`. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.FirearmsControl.GeneralProvisions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/GeneralProvisions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_04_030/articles/第001、002、003、005条.md`; national coverage registration is in [`data/semantic_coverage/firearms-general-provisions.json`](../../../../data/semantic_coverage/firearms-general-provisions.json).
