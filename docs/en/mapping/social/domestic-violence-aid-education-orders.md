## Anti-Domestic Violence Law Arts. 19, 22, 27, 29, 32: Legal Aid, Perpetrator Education, Protection Order Conditions/Measures and Service/Enforcement (Thematic Batch)

The [Anti-Domestic Violence Law of the People's Republic of China](https://xxgk.jcgov.gov.cn/szfgzbm/jcsgaj/fdzdgknr_31177/fgwj_31187/202203/t20220321_1570738.shtml) (`cn_06_023`) was adopted on 2015-12-27 and, under Art. 38, took effect on 2016-03-01. This thematic batch covers legal aid and litigation fee deferral/reduction/exemption (Art. 19, 2 paragraphs), perpetrator legal education and psychological counseling (Art. 22), three conditions for a personal safety protection order (Art. 27), four categories of measures (Art. 29) and service/enforcement division (Art. 32), 7 models in total.

Module `CnLaw.Semantics.Social.DomesticViolence.AidEducationAndOrders`, same namespace. It does not duplicate existing `DomesticViolence.Handling`, `DomesticViolence.Liability`, `FamilyViolence.Protection`, `ProtectionOrders.FilingAndReview` or the in-flight Arts. 8–12 PR.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 19(1) | Legal aid institution ∧ DV victim → provide legal aid according to law. | `art19_paragraph1_iff`, `art19_paragraph1_negated_iff`, `art19_paragraph1_edges` |
| Art. 19(2) | People's court ∧ DV victim → defer, reduce or exempt litigation fees according to law. | `art19_paragraph2_iff`, `art19_paragraph2_negated_iff`, `art19_paragraph2_edges` |
| Art. 22 (legal education) | Trade union/CYL/Women's Federation/Disabled Persons' Federation/residents'/villagers' committees etc. ∧ perpetrator → provide legal education. | `art22_legal_education_iff`, `art22_legal_education_negated_iff`, `art22_legal_education_edges` |
| Art. 22 (counseling) | An organization covered by this article may provide necessary counseling to a person who is a perpetrator or a victim of domestic violence. If both roles are ruled out, this article grants no such authority. If eligibility is unresolved and all other conditions hold, the result is undetermined. | `art22_counseling_iff`, `art22_counseling_negated_iff`, `art22_counseling_edges` |
| Art. 27 | Clear respondent ∧ specific request ∧ suffered DV or faces real danger → three protection order conditions hold. | `art27_iff`, `art27_negated_iff`, `art27_edges` |
| Art. 29 | Protection order made → first three listed measures authorized; fourth "other measures" must protect applicant's personal safety; without order the measure authorization fails. | `art29_measures_article`, `art29_iff`, `art29_negated_iff`, `art29_edges` |
| Art. 32 | Protection order made → served on applicant/respondent/public security organ/residents' and villagers' committees etc. ∧ enforced by court ∧ public security organ and committees assist enforcement. | `art32_iff`, `art32_negated_iff`, `art32_edges` |

**Scope.** Arts. 8–12 and 35–38 are addressed in #4581 and #5356. External evidence or authoritative interpretation must establish the organization’s eligibility, the recipient’s status and the need for counseling under Art. 22, as well as the scope of “other measures” under Art. 29(4).

**Usage note.** All 7 models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values.

**Validation.** `lake build CnLaw.Semantics.Social.DomesticViolence.AidEducationAndOrders`; `python scripts/check_semantics_conformance.py --base origin/main`; `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/AidEducationAndOrders.lean --max-mutants-per-module 77 --check-downstream` (all 77 candidates were valid and all 77 were detected); `python scripts/check_anti_false_negative.py --files CnLaw/Semantics/Social/DomesticViolence/AidEducationAndOrders.lean` (0 blocking). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_06_023/articles/第019、022、027、029、032条.md`; national coverage registration is in [`data/semantic_coverage/domestic-violence-aid-education-orders.json`](../../../../data/semantic_coverage/domestic-violence-aid-education-orders.json).
