## Anti-Telecom Fraud Law Art. 27: police combating mechanism, team cooperation and filing investigation

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 27: public security organs shall establish and improve combating mechanisms, strengthen specialized teams and technical construction, closely cooperate across police types and local organs, and effectively punish fraud according to law. Upon receiving a report or discovering fraud, public security organs shall file and investigate under the Criminal Procedure Law.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.PoliceDuties`, namespace `CnLaw.Semantics.AntiTelecomFraud.PoliceDuties`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 27 para. 1 (mechanism and team) | Public security organ ∧ establishes working mechanism ∧ strengthens specialized team/technical construction ∧ police types/local organs cooperate ∧ punishes effectively according to law → para. 1 satisfied. | `art27_mechanism_and_team_iff`, `art27_mechanism_and_team_negated_iff`, `art27_mechanism_and_team_edges` |
| Article 27 para. 2 (filing and investigation) | Receives report or discovers fraud ∧ files and investigates under Criminal Procedure Law → para. 2 satisfied. | `art27_filing_and_investigation_iff`, `art27_filing_and_investigation_negated_iff`, `art27_filing_and_investigation_edges` |

**Outside this module.** The assessment of “specialized teams and technical construction”, “police types and local organs” and “filing and investigation under the Criminal Procedure Law” — all determined by external norms or facts.

**Scope note.** Para. 1 of Article 27 is a five-way conjunction; para. 2 is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PoliceDuties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PoliceDuties.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第027条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-police-duties.json`](../../../../data/semantic_coverage/anti-telecom-fraud-police-duties.json).
