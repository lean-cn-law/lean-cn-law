## Anti-Telecom Fraud Law Art. 7: close coordination and professional workforce building

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 7: relevant departments and units shall cooperate closely, achieve cross-industry and cross-region coordination and rapid linkage, strengthen professional workforce building, and effectively combat and govern telecom network fraud.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.Coordination`, namespace `CnLaw.Semantics.AntiTelecomFraud.Coordination`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 7 (close coordination and workforce building) | Relevant departments/units ∧ close cooperation ∧ cross-industry/region coordination and rapid linkage ∧ professional team building ∧ effective combating and governance → Article 7 satisfied. | `art7_coordination_iff`, `art7_coordination_negated_iff`, `art7_coordination_edges` |

**Outside this module.** The assessment of “relevant departments and units”, “close cooperation”, “cross-industry/region coordination and rapid linkage”, “professional workforce building” and “effective combating and governance” — all determined by external norms or facts.

**Scope note.** Article 7 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Coordination`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Coordination.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第007条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-coordination.json`](../../../../data/semantic_coverage/anti-telecom-fraud-coordination.json).
