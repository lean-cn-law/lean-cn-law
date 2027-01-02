## Red Cross Law Art. 18: Support for Red Cross Public Welfare Undertakings

Article 18 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) provides that the State supports public welfare undertakings run by the Red Cross that are consistent with its purposes.

Module `CnLaw.Semantics.Social.RedCrossSociety.PublicWelfareSupport`, namespace `CnLaw.Semantics.Social.RedCrossSociety.PublicWelfareSupport`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 18 (support for public welfare undertakings) | Red Cross runs public welfare undertakings consistent with its purposes ∧ State gives support → Art. 18 holds. | `art18_public_welfare_support_iff`, `art18_public_welfare_support_negated_iff`, `art18_public_welfare_support_edges` |

**Not included.** Specific findings on public welfare undertakings, consistency with purposes and State support are left to external facts or authoritative interpretation.

**Usage note.** Art. 18 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.PublicWelfareSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/PublicWelfareSupport.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第018条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-public-welfare-support.json`](../../../../data/semantic_coverage/red-cross-public-welfare-support.json).
