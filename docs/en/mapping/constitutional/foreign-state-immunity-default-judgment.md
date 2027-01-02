## Foreign State Immunity Law Art. 18: default judgment and appeal period

The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01), Article 18: after service is completed, if the foreign state fails to appear within the period designated by the PRC court, the court shall ex officio ascertain whether the foreign state enjoys jurisdictional immunity; where the foreign state does not enjoy jurisdictional immunity, the court may enter a default judgment, but only six months after the date of service of process; a default judgment shall be served in accordance with Article 17; the period for a foreign state to appeal a default judgment is six months from the date of service of the judgment.

Module `CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal`, namespace `CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal`. Distinct from the existing `Immunity` modules; no duplication.

The model captures both six-month periods with exact Nat month counts: default judgment requires `monthsAfterService ≥ 6`; appeal requires `monthsSinceJudgmentService ≤ 6`.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 18(1) | Service completed ∧ fails to appear within designated period ∧ ex officio immunity ascertainment ∧ no jurisdictional immunity ∧ may enter default judgment ∧ six months after service → Article 18(1) satisfied. | `art18_default_judgment_iff`, `art18_default_judgment_negated_iff`, `art18_default_judgment_edges` |
| Article 18(2) | Court enters default judgment ∧ served per Article 17 → Article 18(2) satisfied. | `art18_default_judgment_service_iff`, `art18_default_judgment_service_negated_iff`, `art18_default_judgment_service_edges` |
| Article 18(3) | Foreign state appeals default judgment ∧ within six months from service of judgment → Article 18(3) satisfied. | `art18_default_judgment_appeal_iff`, `art18_default_judgment_appeal_negated_iff`, `art18_default_judgment_appeal_edges` |

**Outside this module.** The assessment of service, appearance, immunity ascertainment, default judgment conditions and appeal period — all determined by external norms or facts.

**Scope note.** Article 18 is verified in three paragraphs, each a conjunction. All three models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_052/articles/第018条.md`; national coverage entries are in [`data/semantic_coverage/foreign-state-immunity-default-judgment.json`](../../../../data/semantic_coverage/foreign-state-immunity-default-judgment.json).
