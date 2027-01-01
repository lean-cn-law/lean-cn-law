## Anti-Domestic Violence Law Arts. 35–38: Failure-to-Report Sanctions, State Staff Liability, Reference Application and Commencement (Thematic Batch)

The [Anti-Domestic Violence Law of the People's Republic of China](https://xxgk.jcgov.gov.cn/szfgzbm/jcsgaj/fdzdgknr_31177/fgwj_31187/202203/t20220321_1570738.shtml) (`cn_06_023`) was adopted on 2015-12-27 and, under Art. 38, took effect on 2016-03-01. This batch covers Art. 35 sanctions for listed institutions' failure to report under Art. 14 causing serious consequences, Art. 36 disciplinary and criminal liability of state staff, Art. 37 reference application to violence between persons living together other than family members, and Art. 38 commencement date, with 5 models in total. Together with existing modules and in-flight PRs this completes 38/38 articles of the Law covered by open PRs.

Module `CnLaw.Semantics.Social.DomesticViolence.LiabilityAndSupplementary`, same namespace. It does not duplicate existing `DomesticViolence.Liability` (Arts. 33, 34), `DomesticViolence.Handling`, `FamilyViolence.Protection`, `ProtectionOrders.*`, or the in-flight Arts. 8–12 PR.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 35 | Listed institution/staff ∧ failed to report to public security organ under Art. 14 ∧ caused serious consequences → superior department or the unit sanctions directly responsible managers/personnel. | `art35_iff`, `art35_negated_iff`, `art35_edges` |
| Art. 36 (discipline) | State staff responsible for anti-DV work ∧ dereliction/abuse/favoritism → disciplinary sanction according to law. | `art36_discipline_iff`, `art36_discipline_negated_iff`, `art36_discipline_edges` |
| Art. 36 (criminal) | State staff responsible for anti-DV work ∧ dereliction/abuse/favoritism ∧ constitutes crime → criminal liability according to law. | `art36_criminal_iff`, `art36_criminal_negated_iff`, `art36_criminal_edges` |
| Art. 37 | Persons living together other than family members ∧ violence → this Law applies by reference. | `art37_iff`, `art37_negated_iff`, `art37_edges` |
| Art. 38 | Effective from 2016-03-01; valid dates on or after 2016-03-01 established, earlier negated, invalid undetermined. | `art38_effective_iff`, `art38_effective_date_boundary` |

**Not included in this batch.** After this batch all articles of the Law are covered by open PRs in this batch system; specific reporting duty under Art. 14 and serious consequences in Art. 35, crime elements in Art. 36, and cohabiting relation scope in Art. 37 remain for legal review and authoritative interpretation. Nothing here characterises a legislative defect.

**Usage note.** All 5 models give dual iff characterisations for `.established` and `.negated` (#3066); the date model additionally characterises invalid dates as undetermined.

**Validation.** `lake build CnLaw.Semantics.Social.DomesticViolence.LiabilityAndSupplementary`; `python scripts/check_semantics_conformance.py --base origin/main`; `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/LiabilityAndSupplementary.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived); `python scripts/check_anti_false_negative.py --files CnLaw/Semantics/Social/DomesticViolence/LiabilityAndSupplementary.lean` (0 blocking). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_06_023/articles/第035至038条.md`; national coverage registration is in [`data/semantic_coverage/domestic-violence-liability-supplementary.json`](../../../../data/semantic_coverage/domestic-violence-liability-supplementary.json).
