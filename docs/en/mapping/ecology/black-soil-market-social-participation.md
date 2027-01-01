## Black Soil Protection Law Art. 25: Social Capital, Insurance Business and Cooperative Benefit-Linking

Article 25 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) has three paragraphs covering the three principles and investor protection for social capital investment, encouragement of black soil protection-related insurance business, and support for cooperatives etc. to establish benefit-linking and socialized service mechanisms with farmers.

Module `CnLaw.Semantics.Ecology.BlackSoil.MarketAndSocialParticipation`, namespace `CnLaw.Semantics.BlackSoil.MarketAndSocialParticipation`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 25 para. 1 | Three principles ∧ encourage social capital investment ∧ protect investors → para. 1 holds. | `art25_paragraph1_iff`, `art25_paragraph1_negated_iff`, `art25_paragraph1_edges` |
| Art. 25 para. 2 | Encourage insurance institutions to carry out insurance business ∧ business related to black soil protection → para. 2 holds. | `art25_paragraph2_iff`, `art25_paragraph2_negated_iff`, `art25_paragraph2_edges` |
| Art. 25 para. 3 | Benefit-linking mechanism ∧ socialized service mechanism ∧ appropriate scale operation ∧ quality/brand/standardized production ∧ improved output efficiency → para. 3 holds. | `art25_paragraph3_iff`, `art25_paragraph3_negated_iff`, `art25_paragraph3_edges` |

**Not included.** Specific findings on social capital, insurance business, benefit-linking, socialized services and scale operation are left to external facts or authoritative interpretation; "farmer cooperatives, enterprises etc." is non-exhaustive; para. 2 is encouraging rather than mandatory insurance.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.MarketAndSocialParticipation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/MarketAndSocialParticipation.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第025条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-market-social-participation.json`](../../../../data/semantic_coverage/black-soil-market-social-participation.json).
