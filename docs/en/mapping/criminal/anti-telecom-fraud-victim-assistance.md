## Anti-Telecom Fraud Law Art. 34: warning and dissuasion system, recovery/return and victim assistance

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 34: public security, with finance/telecom/cyberspace departments, organizes the establishment of a warning and dissuasion system and takes timely dissuasion measures for potential victims; strengthens recovery of stolen goods/damages, improves funds disposal systems and timely returns lawful property; victims in major living difficulty meeting State assistance conditions shall be assisted according to rules.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.VictimAssistance`, namespace `CnLaw.Semantics.AntiTelecomFraud.VictimAssistance`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 34 sentence 1 (warning and dissuasion) | Public security with finance/telecom/cyberspace departments ∧ organizes warning/dissuasion system ∧ timely dissuasion for potential victims → sentence satisfied. | `art34_warning_dissuasion_iff`, `art34_warning_dissuasion_negated_iff`, `art34_warning_dissuasion_edges` |
| Article 34 sentence 2 (recovery and return) | Strengthens recovery of stolen goods/damages ∧ improves funds disposal system ∧ timely returns lawful property → sentence satisfied. | `art34_recovery_and_return_iff`, `art34_recovery_and_return_negated_iff`, `art34_recovery_and_return_edges` |
| Article 34 sentence 3 (victim assistance) | Major living difficulty ∧ meets State assistance conditions ∧ assistance granted according to rules → sentence satisfied. | `art34_victim_assistance_iff`, `art34_victim_assistance_negated_iff`, `art34_victim_assistance_edges` |

**Outside this module.** The assessment of the listed concepts — all determined by external norms or facts.

**Scope note.** All three sentences of Article 34 are three-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.VictimAssistance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.VictimAssistance.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第034条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-victim-assistance.json`](../../../../data/semantic_coverage/anti-telecom-fraud-victim-assistance.json).
