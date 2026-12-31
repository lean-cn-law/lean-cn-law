## Enterprise Bankruptcy Law Art. 72: reorganization period

The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01), Article 72: the period from the date the people's court rules to reorganize the debtor until the reorganization procedure terminates is the reorganization period.

Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.ReorganizationPeriod`, namespace `CnLaw.Semantics.Bankruptcy.ReorganizationPeriod`. Distinct from the existing `Bankruptcy` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 72 (reorganization period) | From court ruling to reorganize until termination of reorganization procedure → Article 72 satisfied. | `art72_reorganization_period_iff`, `art72_reorganization_period_negated_iff`, `art72_reorganization_period_edges` |

**Outside this module.** The assessment of the reorganization ruling date and termination date — all determined by external norms or facts.

**Scope note.** Article 72 is a single-element requirement. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.ReorganizationPeriod`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.ReorganizationPeriod.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; killed 2/2, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/enterprise_bankruptcy_law.md`, Article 72; national coverage entries are in [`data/semantic_coverage/bankruptcy-reorganization-period.json`](../../../../data/semantic_coverage/bankruptcy-reorganization-period.json).
