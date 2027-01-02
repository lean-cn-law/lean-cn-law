## Intangible Cultural Heritage Law Art. 37: Rational Utilisation, Support and Tax Preferences

Article 37 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides in three paragraphs for rational development and utilisation of intangible cultural heritage resources, support and protection duties in utilisation, and local government support and tax preferences.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.DevelopmentAndUtilization`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.DevelopmentAndUtilization`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 37(1) (rational utilisation) | Gives play to special resource advantages ∧ on the basis of effective protection ∧ rationally uses representative items to develop cultural products and services → paragraph 1 holds. | `art37_rational_utilization_iff`, `art37_rational_utilization_negated_iff`, `art37_rational_utilization_edges` |
| Art. 37(2) (support and protection duties) | Develops and utilises representative items ∧ supports representative transmitters ∧ protects component objects and places → paragraph 2 holds. | `art37_utilization_obligations_iff`, `art37_utilization_obligations_negated_iff`, `art37_utilization_obligations_edges` |
| Art. 37(3) first sentence (local support) | County-level or above local government ∧ supports units rationally utilising representative items → first sentence holds. | `art37_local_government_support_iff`, `art37_local_government_support_negated_iff`, `art37_local_government_support_edges` |
| Art. 37(3) second sentence (tax preferences) | Unit rationally utilises representative items ∧ enjoys State tax preferences per law → second sentence holds. | `art37_tax_preference_iff`, `art37_tax_preference_negated_iff`, `art37_tax_preference_edges` |

**Not included.** Specific findings on special advantages, effective protection, rational utilisation, support and tax preferences are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs and clauses are modeled separately; the two models of paragraph 3 share its complete quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.DevelopmentAndUtilization`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/DevelopmentAndUtilization.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第037条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-development-utilization.json`](../../../../data/semantic_coverage/intangible-heritage-development-utilization.json).
