## Anti-Telecom Fraud Law Art. 37: international law enforcement and judicial cooperation

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 37: the State Council public security department, with diplomatic departments, shall strengthen international law enforcement and judicial cooperation, establish effective cooperation mechanisms with relevant countries, regions and international organizations, enhance cooperation in information exchange, evidence investigation, investigation and capture, and recovery of stolen funds through international police cooperation, and effectively combat cross-border telecom fraud.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.InternationalCooperation`, namespace `CnLaw.Semantics.AntiTelecomFraud.InternationalCooperation`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 37 (international law enforcement and judicial cooperation) | Public security with diplomatic departments ∧ strengthens cooperation ∧ establishes effective mechanisms ∧ enhances multi-domain cooperation ∧ combats cross-border fraud → Article 37 satisfied. | `art37_international_cooperation_iff`, `art37_international_cooperation_negated_iff`, `art37_international_cooperation_edges` |

**Outside this module.** The assessment of “international law enforcement and judicial cooperation”, “effective cooperation mechanisms”, “international police cooperation” and “cross-border fraud” — all determined by external norms or facts.

**Scope note.** Article 37 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternationalCooperation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternationalCooperation.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第037条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-international-cooperation.json`](../../../../data/semantic_coverage/anti-telecom-fraud-international-cooperation.json).
