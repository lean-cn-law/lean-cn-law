## Anti-Telecom Fraud Law Art. 8: publicity, education and prevention duties of units and individuals

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 8: governments and departments shall strengthen publicity, popularize law and knowledge and improve public awareness; specified departments and village/residents committees shall conduct targeted education for the elderly and youth based on victim distribution, with five-entry activities; units shall strengthen internal prevention and educate staff; individuals shall strengthen fraud prevention awareness; units and individuals shall assist and cooperate with departments under this Law.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicEducation`, namespace `CnLaw.Semantics.AntiTelecomFraud.PublicEducation`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 8 para. 1 (public education) | Governments/departments ∧ strengthen publicity ∧ popularize law/knowledge ∧ improve public awareness → para. 1 satisfied. | `art8_public_education_iff`, `art8_public_education_negated_iff`, `art8_public_education_edges` |
| Article 8 para. 2 (targeted education) | Specified departments/committees ∧ victim distribution characteristics ∧ elderly/youth education ∧ targeted precision ∧ five-entry activities → para. 2 satisfied. | `art8_targeted_education_iff`, `art8_targeted_education_negated_iff`, `art8_targeted_education_edges` |
| Article 8 para. 3 sentence 1 (internal prevention) | Each unit ∧ strengthens internal prevention ∧ educates staff → sentence satisfied. | `art8_internal_prevention_iff`, `art8_internal_prevention_negated_iff`, `art8_internal_prevention_edges` |
| Article 8 para. 3 sentence 2 (individual awareness) | Individual ∧ strengthens fraud prevention awareness → sentence satisfied. | `art8_individual_awareness_iff`, `art8_individual_awareness_negated_iff`, `art8_individual_awareness_edges` |
| Article 8 para. 3 sentence 3 (assistance and cooperation) | Unit/individual ∧ assists and cooperates with departments under this Law → sentence satisfied. | `art8_assistance_cooperation_iff`, `art8_assistance_cooperation_negated_iff`, `art8_assistance_cooperation_edges` |

**Outside this module.** The assessment of specific concepts such as “publicity”, “law and knowledge”, “defense and detection awareness”, “victim distribution”, “targeted and precise”, “internal prevention”, “awareness” and “assistance and cooperation” — all determined by external norms or facts.

**Scope note.** The five groups of rules in Article 8 are conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicEducation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicEducation.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第008条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-public-education.json`](../../../../data/semantic_coverage/anti-telecom-fraud-public-education.json).
