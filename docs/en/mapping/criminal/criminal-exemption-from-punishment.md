## Criminal Law Art. 37: exemption from criminal punishment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 37: where the circumstances of a crime are minor and no punishment is needed, the offender may be exempted from criminal punishment; however, depending on the case, the offender may be admonished, ordered to make a statement of repentance, apologise or compensate for losses, or be given administrative punishment or sanction by the competent department.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ExemptionFromPunishmentCrime` · namespace `CnLaw.Semantics.CriminalExemptionFromPunishment`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 37 (exemption from criminal punishment) | Minor circumstances ∧ no need for punishment → may be exempted from criminal punishment. | `art37_exemption_iff`, `art37_exemption_negated_iff`, `art37_exemption_edges` |

**Outside this module.** The assessment of “minor circumstances” and “no need for punishment”; discretion (“may”); non-penal measures such as admonition, statement of repentance, apology, compensation, or administrative punishment or sanction — all determined by external norms or facts.

**Scope note.** The requirement of Article 37 for exemption from criminal punishment is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Defect-ledger note.** The 2 leads returned by `--lookup` concern Article 37(2) of the Company Law and Article 37(1) of the Law on Combating Desertification, not Criminal Law Art. 37; this model does not erase them.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ExemptionFromPunishmentCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ExemptionFromPunishmentCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第037条.md`; national coverage entries are in [`data/semantic_coverage/criminal-exemption-from-punishment.json`](../../../../data/semantic_coverage/criminal-exemption-from-punishment.json).
