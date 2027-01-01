## Criminal Law Art. 3: legality principle (nullum crimen sine lege)

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 3: where the law expressly provides that an act is a crime, the offender shall be convicted and punished according to law; where the law does not expressly provide that an act is a crime, the offender shall not be convicted and punished.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.LegalityPrincipleCrime` · namespace `CnLaw.Semantics.CriminalLegalityPrinciple`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 3 (legality principle) | Law expressly provides the act as a crime → convicted and punished according to law; law does not expressly provide → shall not be convicted and punished; the two tiers are exclusive and exhaustive. | `art3_legality_tiers_iff`, `art3_legality_tiers_negated_iff`, `art3_legality_tiers_exclusive`, `art3_legality_tiers_edges` |

**Outside this module.** The scope of “expressly provided by law”, legal interpretation (including the prohibition of analogy) and the elements of specific offences — all determined by external norms or facts.

**Scope note.** Article 3 divides conviction-and-punishment and no-conviction-and-punishment by whether the law expressly provides for the crime (exclusive and exhaustive; the negative tier is the negation of the positive tier). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LegalityPrincipleCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.LegalityPrincipleCrime.lean --check-downstream` (5 candidates: 5 valid, 0 invalid; killed 5/5, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第003条.md`; national coverage entries are in [`data/semantic_coverage/criminal-legality-principle.json`](../../../../data/semantic_coverage/criminal-legality-principle.json).
