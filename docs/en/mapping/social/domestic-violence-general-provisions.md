## Anti-Domestic Violence Law Arts. 1–6: General Provisions (Chapter Batch)

The [Anti-Domestic Violence Law of the People's Republic of China](https://xxgk.jcgov.gov.cn/szfgzbm/jcsgaj/fdzdgknr_31177/fgwj_31187/202203/t20220321_1570738.shtml) (`cn_06_023`) was adopted on 2015-12-27 and, under Art. 38, took effect on 2016-03-01. This chapter batch covers Chapter 1 General Provisions Arts. 1–6 (Art. 3 with 3 paragraphs, Art. 4 with 3, Art. 5 with 3, Art. 6 with 4), 15 models in total.

Module `CnLaw.Semantics.Social.DomesticViolence.GeneralProvisions`, same namespace. It does not duplicate existing `DomesticViolence.Handling`, `DomesticViolence.Liability`, `FamilyViolence.Protection`, `ProtectionOrders.*`, or the in-flight Arts. 8–12 PR.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 | Prevent and stop DV ∧ protect family members' lawful rights ∧ maintain equal/harmonious/civilized family relations ∧ promote family harmony and social stability → legislative purposes hold. | `art1_iff`, `art1_negated_iff`, `art1_edges` |
| Art. 2 | Between family members ∧ listed or similar means ∧ physical/mental harm → is DV under this Law; incomplete elements mean not triggered. | `art2_iff`, `art2_negated_iff`, `art2_edges` |
| Art. 3(1) | Help each other ∧ care for each other ∧ live in harmony ∧ perform family obligations → requirements hold. | `art3_paragraph1_iff`, `art3_paragraph1_negated_iff`, `art3_paragraph1_edges` |
| Art. 3(2) | State responsibility ∧ society responsibility ∧ each family's responsibility → shared responsibility holds. | `art3_paragraph2_iff`, `art3_paragraph2_negated_iff`, `art3_paragraph2_edges` |
| Art. 3(3) | Conduct is any form of DV → state prohibition applies; otherwise not triggered. | `art3_paragraph3_iff`, `art3_paragraph3_negated_iff`, `art3_paragraph3_edges` |
| Art. 4(1) | Women/children work body of county-level or above government → organize/coordinate ∧ guide/supervise ∧ urge relevant departments. | `art4_paragraph1_iff`, `art4_paragraph1_negated_iff`, `art4_paragraph1_edges` |
| Art. 4(2) | Listed actors → act under this Law and relevant laws ∧ do DV work. | `art4_paragraph2_iff`, `art4_paragraph2_negated_iff`, `art4_paragraph2_edges` |
| Art. 4(3) | People's governments at all levels → provide necessary funding guarantee. | `art4_paragraph3_iff`, `art4_paragraph3_negated_iff`, `art4_paragraph3_edges` |
| Art. 5(1) | Prevention primary ∧ combine education, correction and punishment → principle holds. | `art5_paragraph1_iff`, `art5_paragraph1_negated_iff`, `art5_paragraph1_edges` |
| Art. 5(2) | Respect victim's true wishes ∧ protect parties' privacy → requirement holds. | `art5_paragraph2_iff`, `art5_paragraph2_negated_iff`, `art5_paragraph2_edges` |
| Art. 5(3) | Special group ∧ suffered domestic violence → give special protection; either premise failing means not triggered. | `art5_paragraph3_iff`, `art5_paragraph3_negated_iff`, `art5_paragraph3_edges` |
| Art. 6(1) | Family virtue publicity/education ∧ popularize anti-DV knowledge ∧ enhance awareness → state duty holds. | `art6_paragraph1_iff`, `art6_paragraph1_negated_iff`, `art6_paragraph1_edges` |
| Art. 6(2) | Trade unions/CYL/Women's Federations/Disabled Persons' Federations ∧ own scope → organize publicity/education. | `art6_paragraph2_iff`, `art6_paragraph2_negated_iff`, `art6_paragraph2_edges` |
| Art. 6(3) | Broadcast/TV/newspapers/internet and similar media → carry out publicity. | `art6_paragraph3_iff`, `art6_paragraph3_negated_iff`, `art6_paragraph3_edges` |
| Art. 6(4) | Schools/kindergartens → carry out education. | `art6_paragraph4_iff`, `art6_paragraph4_negated_iff`, `art6_paragraph4_edges` |

**Not included in this batch.** Arts. 7–38 are outside this batch; Arts. 8–12 have an in-flight thematic PR and are not duplicated; Arts. 19, 22, 27, 29, 32, 35–38 remain for later batches. Specific findings on "etc." means in Art. 2, family members, DV and special groups are left to external facts or authoritative interpretation; nothing here characterises a legislative defect.

**Usage note.** All 15 models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values.

**Validation.** `lake build CnLaw.Semantics.Social.DomesticViolence.GeneralProvisions`; `python scripts/check_semantics_conformance.py --base origin/main`; `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/GeneralProvisions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived); `python scripts/check_anti_false_negative.py --files CnLaw/Semantics/Social/DomesticViolence/GeneralProvisions.lean` (0 blocking). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_06_023/articles/第001至006条.md`; national coverage registration is in [`data/semantic_coverage/domestic-violence-general-provisions.json`](../../../../data/semantic_coverage/domestic-violence-general-provisions.json).
