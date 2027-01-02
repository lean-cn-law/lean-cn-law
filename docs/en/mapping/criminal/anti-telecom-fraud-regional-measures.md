## Anti-Telecom Fraud Law Art. 35: temporary risk prevention measures in specific regions

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 35: with the decision or approval of the State Council anti-telecom fraud mechanism, public security, finance and telecom departments may, according to relevant State regulations, take necessary temporary risk prevention measures for specific regions with severe telecom fraud activity.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.RegionalMeasures`, namespace `CnLaw.Semantics.AntiTelecomFraud.RegionalMeasures`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 35 (temporary risk prevention measures in specific regions) | Decided/approved by State Council mechanism ∧ public security/finance/telecom departments ∧ specific region with serious fraud ∧ takes necessary temporary measures under State regulations → Article 35 satisfied. | `art35_regional_measures_iff`, `art35_regional_measures_negated_iff`, `art35_regional_measures_edges` |

**Outside this module.** The assessment of “State Council mechanism”, “specific regions with serious fraud” and “temporary risk prevention measures” — all determined by external norms or facts.

**Scope note.** Article 35 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RegionalMeasures`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RegionalMeasures.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第035条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-regional-measures.json`](../../../../data/semantic_coverage/anti-telecom-fraud-regional-measures.json).
